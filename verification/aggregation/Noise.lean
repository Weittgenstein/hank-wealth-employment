import Std

set_option autoImplicit false

namespace Hank.Noise
open Lean.Grind Std

variable {R X Q S Y : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A question is selected using only the seed and previous answers.
    After the last real question a dummy question can pad the record.
    The output is a joint path (including seed and future innovations). -/
structure Rule (R Q S Y : Type) where
  ask : S → List R → Q
  decode : (S → List R) → Y

variable (A : Rule R Q S Y) (test : Q → X → R)

def play (oracle : Q → R) (seed : S) : Nat → List R
  | 0 => []
  | n+1 =>
    let past := play oracle seed n
    oracle (A.ask seed past) :: past

def truthful (x : X) (q : Q) := test q x

/-- A fixed alternative population supplies answers until the change
    would exceed the error allowance. Then use the true answer. -/
noncomputable def imitate (x y : X) (σ : R) (q : Q) : R := by
  classical
  exact if test q y ≤ test q x + σ ∧ test q x ≤ test q y + σ
        then test q y else test q x

theorem admissible (x y : X) {σ : R} (h : 0 ≤ σ) (q : Q) :
    imitate test x y σ q ≤ test q x + σ ∧
    test q x ≤ imitate test x y σ q + σ := by
  unfold imitate
  split <;> grind

variable (d : X → X → R)
def normalized : Prop :=
  ∀ q x y, test q y ≤ test q x + d x y ∧ test q x ≤ test q y + d x y

theorem transcript (hl : normalized test d) {x y : X} {σ : R} (h : d x y ≤ σ)
    (seed : S) (n : Nat) :
    play A (imitate test x y σ) seed n = play A (truthful test y) seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [play, ih, List.cons.injEq, and_true]
    have he := hl (A.ask seed (play A (truthful test y) seed n)) x y
    unfold imitate truthful
    unfold truthful at he
    split <;> grind

variable (target : X → Y) (loss : Y → Y → R)

/-- It suffices to test the worst risk against deterministic imitation
    oracles, all of which are admissible by the first theorem. -/
def covers (n : Nat) (σ r : R) : Prop :=
  ∀ x y, loss (target x)
    (A.decode (fun s => play A (imitate test x y σ) s n)) ≤ r

theorem pair (hl : normalized test d)
    (tri : ∀ a b c, loss a b ≤ loss a c + loss b c)
    {n : Nat} {σ r : R} (risk : covers A test target loss n σ r)
    {x y z : X} (hx : d x z ≤ σ) (hy : d y z ≤ σ) :
    loss (target x) (target y) ≤ r + r := by
  have a := risk x z
  have b := risk y z
  rw [funext (fun s => transcript A test d hl hx s n)] at a
  rw [funext (fun s => transcript A test d hl hy s n)] at b
  have t := tri (target x) (target y)
    (A.decode (fun s => play A (truthful test z) s n))
  grind

/-- Number of equal subintervals in the scalar field. -/
def count : Nat → R
  | 0 => 0
  | m+1 => count m + 1

theorem chain (hl : normalized test d)
    (tri : ∀ a b c, loss a b ≤ loss a c + loss b c)
    (sym : ∀ a b, loss a b = loss b a)
    (zero : ∀ a, loss a a = 0)
    {n : Nat} {σ r : R} (risk : covers A test target loss n σ r)
    (point mid : Nat → X) (m : Nat)
    (step : ∀ i, i < m → d (point i) (mid i) ≤ σ ∧ d (point (i+1)) (mid i) ≤ σ) :
    loss (target (point 0)) (target (point m)) ≤ count m * (r+r) := by
  induction m with
  | zero => rw [zero, count]; grind
  | succ m ih =>
    have u := ih (fun i hi => step i (by omega))
    have v := pair A test d target loss hl tri risk
      (step m (by omega)).1 (step m (by omega)).2
    have t := tri (target (point 0)) (target (point (m+1))) (target (point m))
    rw [sym (target (point (m+1))) (target (point m))] at t
    rw [count]
    grind

theorem floor (hl : normalized test d)
    (tri : ∀ a b c, loss a b ≤ loss a c + loss b c)
    (sym : ∀ a b, loss a b = loss b a)
    (zero : ∀ a, loss a a = 0)
    {n : Nat} {σ r : R} (risk : covers A test target loss n σ r)
    (point mid : Nat → X) (m : Nat)
    (step : ∀ i, i < m → d (point i) (mid i) ≤ σ ∧ d (point (i+1)) (mid i) ≤ σ)
    (hs : 0 ≤ σ) (hr : 0 ≤ r) (hm : 2*σ*count m ≤ 3) :
    σ * loss (target (point 0)) (target (point m)) ≤ 3*r := by
  have u := chain A test d target loss hl tri sym zero risk point mid m step
  have v := OrderedRing.mul_le_mul_of_nonneg_left u hs
  have w := OrderedRing.mul_le_mul_of_nonneg_left hm hr
  grind

end Hank.Noise

#print axioms Hank.Noise.admissible
#print axioms Hank.Noise.transcript
#print axioms Hank.Noise.pair
#print axioms Hank.Noise.chain
#print axioms Hank.Noise.floor

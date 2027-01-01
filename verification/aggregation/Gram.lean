import Std

set_option autoImplicit false

namespace Hank.Secants
open Lean.Grind Std

variable {R E : Type} [Field R] [LE R]

/-- The real inner product identities needed on the replicated space.
    No completeness or nondegeneracy is required. -/
structure Pairing (R E : Type) [Field R] [LE R] where
  zero : E
  step : E → R → E → E
  dot : E → E → R
  symm : ∀ x y, dot x y = dot y x
  pos : ∀ x, 0 ≤ dot x x
  base : ∀ y, dot zero y = 0
  linear : ∀ x a y z, dot (step x a y) z = dot x z + a * dot y z

variable (P : Pairing R E) (u : Nat → E) (w m cap : Nat → R)

def mix : Nat → E
  | 0 => P.zero
  | n+1 => P.step (mix n) (w n) (u n)

def partialSum : Nat → R
  | 0 => 0
  | n+1 => partialSum n + w n

/-- Cost of a squared prefix envelope. The first increment starts at zero. -/
def cost : Nat → R
  | 0 => 0
  | n+1 => cost n + (cap (n+1) - cap n) * m n

theorem addSquare (x y : E) (a : R) :
    P.dot (P.step x a y) (P.step x a y) =
    P.dot x x + 2*a*P.dot x y + a^2*P.dot y y := by
  rw [P.linear, P.symm x, P.symm y, P.linear, P.linear, P.symm y x]
  grind

theorem crossPrefix (n j : Nat) (hn : n ≤ j)
    (h : ∀ i, i < j → P.dot (u i) (u j) = m j) :
    P.dot (mix P u w n) (u j) = partialSum w n * m j := by
  induction n with
  | zero => rw [mix, partialSum, P.base]; grind
  | succ n ih =>
    rw [mix, partialSum, P.linear, ih (by omega), h n (by omega)]
    grind

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem ordered (i j : Nat) (hi : P.dot (u i) (u i) ≤ m i)
    (hj : P.dot (u j) (u j) ≤ m j) (hij : P.dot (u i) (u j) = m j) :
    m j ≤ m i := by
  have h := P.pos (P.step (u i) (-1) (u j))
  rw [addSquare, hij] at h
  grind

/-- The square of any signed combination, including the unused
    part of its last prefix budget. All Gram hypotheses are finite. -/
theorem reserve (n : Nat) (h₀ : cap 0 = 0)
    (hd : ∀ i, i < n → P.dot (u i) (u i) ≤ m i)
    (hc : ∀ i j, i < j → j < n → P.dot (u i) (u j) = m j)
    (hs : ∀ i, i ≤ n → (partialSum w i)^2 ≤ cap i) :
    P.dot (mix P u w n) (mix P u w n) +
    (cap n - (partialSum w n)^2) * m (n-1) ≤ cost m cap n := by
  induction n with
  | zero => rw [mix, partialSum, cost, P.base, h₀]; grind
  | succ n ih =>
    have prev := ih (fun i h => hd i (by omega))
      (fun i j h h' => hc i j h (by omega)) (fun i h => hs i (by omega))
    have mono : m n ≤ m (n-1) := by
      by_cases h : n = 0
      · subst n; exact le_refl _
      · exact ordered P u m (n-1) n (hd _ (by omega)) (hd _ (by omega))
          (hc _ _ (by omega) (by omega))
    have hd' := OrderedRing.mul_le_mul_of_nonneg_left (hd n (by omega))
      (show 0 ≤ (w n)^2 from OrderedRing.sq_nonneg)
    have move := OrderedRing.mul_le_mul_of_nonneg_left mono
      (show 0 ≤ cap n - (partialSum w n)^2 by have := hs n (by omega); grind)
    rw [mix, addSquare, crossPrefix P u w m n n (by omega)
      (fun i h => hc i n h (by omega)), cost, partialSum, Nat.succ_sub_one]
    grind

theorem envelope (n : Nat) (h₀ : cap 0 = 0)
    (hd : ∀ i, i < n → P.dot (u i) (u i) ≤ m i)
    (hc : ∀ i j, i < j → j < n → P.dot (u i) (u j) = m j)
    (hs : ∀ i, i ≤ n → (partialSum w i)^2 ≤ cap i) :
    P.dot (mix P u w n) (mix P u w n) ≤ cost m cap n := by
  have bound := reserve P u w m cap n h₀ hd hc hs
  cases n with
  | zero => rw [mix, cost, P.base]; grind
  | succ n =>
    have pos := P.pos (u n)
    have diag := hd n (by omega)
    have hn := hs (n+1) (by omega)
    have tail := OrderedRing.mul_nonneg
      (show 0 ≤ cap (n+1) - (partialSum w (n+1))^2 by grind) (show 0 ≤ m n by grind)
    rw [Nat.succ_sub_one] at bound
    grind

theorem uniform (n : Nat) (b : R)
    (hd : ∀ i, i ≤ n → P.dot (u i) (u i) ≤ m i)
    (hc : ∀ i j, i < j → j ≤ n → P.dot (u i) (u j) = m j)
    (hs : ∀ i, i ≤ n → (partialSum w (i+1))^2 ≤ b^2) :
    P.dot (mix P u w (n+1)) (mix P u w (n+1)) ≤ b^2 * m 0 := by
  let c : Nat → R := fun i => if i = 0 then 0 else b^2
  have value : ∀ j, cost m c (j+1) = b^2 * m 0 := by
    intro j
    induction j with
    | zero => simp [cost, c]; grind
    | succ j ih => rw [cost, ih]; simp [c]; grind
  rw [← value n]
  apply envelope P u w m c (n+1) (by simp [c]) (fun i h => hd i (by omega))
    (fun i j h h' => hc i j h (by omega))
  intro i hi
  cases i with
  | zero => simp [partialSum, c]; grind
  | succ i => simpa [c] using hs i (by omega)

/-- Three values within E*x*u^2 of the affine radius profile.
    For u=x^(1/6), the tolerance is E*x^(4/3). The supporting
    line is in wealth, whereas the conclusion is in radius. -/
theorem radiusSlope (x u A E q₀ ql q qr D : R)
    (hx : 0 < x) (hu : 0 < u) (hu' : u ≤ 1)
    (ha : 0 ≤ A) (he : 0 ≤ E)
    (hl : ql ≤ q₀ - A*(x-x*u) + E*x*u^2)
    (hm : q₀ - A*x - E*x*u^2 ≤ q)
    (hr : qr ≤ q₀ - A*(x+x*u) + E*x*u^2)
    (sl : q - ql ≤ (x^2 - (x-x*u)^2)*D)
    (sr : ((x+x*u)^2 - x^2)*D ≤ qr - q) :
    -(A+4*E)*u ≤ 2*x*D + A ∧ 2*x*D + A ≤ (A+4*E)*u := by
  have hp := OrderedRing.mul_pos hx hu
  have pos := OrderedRing.mul_nonneg (show 0 ≤ A+4*E by grind) (show 0 ≤ u by grind)
  constructor
  · have lo : -(A+4*E)*u ≤ (2-u)*(2*x*D+A) := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
      grind
    have lift := OrderedRing.mul_nonneg (show 0 ≤ 1-u by grind) pos
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 2-u by grind)).mp
    grind
  · have hi : (2+u)*(2*x*D+A) ≤ (A+4*E)*u := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
      grind
    have lift := OrderedRing.mul_nonneg (show 0 ≤ 1+u by grind) pos
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 2+u by grind)).mp
    grind

end Hank.Secants

#print axioms Hank.Secants.addSquare
#print axioms Hank.Secants.crossPrefix
#print axioms Hank.Secants.ordered
#print axioms Hank.Secants.reserve
#print axioms Hank.Secants.envelope
#print axioms Hank.Secants.uniform
#print axioms Hank.Secants.radiusSlope

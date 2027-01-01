import Std

set_option autoImplicit false

namespace Hank.Caps
open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def small (x u : R) : Prop := -u ≤ x ∧ x ≤ u

theorem product {x u t v : R} (h : small x u) (ht : 0 ≤ t) (hv : t ≤ v) :
    small (t*x) (v*u) := by
  have l := OrderedRing.mul_le_mul_of_nonneg_left h.1 ht
  have r := OrderedRing.mul_le_mul_of_nonneg_left h.2 ht
  have w := OrderedRing.mul_le_mul_of_nonneg_left hv (show 0 ≤ u by unfold small at h; grind)
  unfold small
  grind

/-- A quadratic sampled at zero, a separated middle node and one.
    Extrapolation to any t in [0,3] is allowed. -/
theorem polynomial {b c d a t u : R}
    (ha : 1 ≤ 4*a) (ha' : 2*a ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 3)
    (h₀ : small b (2*u)) (h₁ : small (b+c*a+d*a^2) (2*u))
    (h₂ : small (b+c+d) (2*u)) :
    small (b+c*t+d*t^2) (398*u) := by
  have hl := OrderedRing.mul_nonneg (show 0 ≤ 4*a-1 by grind)
    (show 0 ≤ 1-a by grind)
  have hp : 1 ≤ 8*(a*(1-a)) := by grind
  have bound : small (d*(a*(1-a))) (4*u) := by
    have left := product h₀ (show 0 ≤ 1-a by grind) (le_refl _)
    have right := product h₂ (show 0 ≤ a by grind) (le_refl _)
    unfold small at left right h₁ ⊢
    grind
  have hd : small d (32*u) := by
    have hu := OrderedRing.mul_nonneg (show 0 ≤ 8*(a*(1-a))-1 by grind)
      (show 0 ≤ u by unfold small at h₀; grind)
    unfold small at bound ⊢
    constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left
      (show 0 < a*(1-a) by grind)).mp <;> grind
  have hc : small c (36*u) := by
    unfold small at h₀ h₂ hd ⊢
    grind
  have hct := product hc ht ht'
  have htt := OrderedRing.mul_nonneg (show 0 ≤ 3-t by grind)
    (show 0 ≤ 3+t by grind)
  have hdt := product hd (show 0 ≤ t^2 from OrderedRing.sq_nonneg) (show t^2 ≤ 9 by grind)
  unfold small at h₀ hct hdt ⊢
  grind

/-- Four values with a common quadratic approximation. -/
def window (x y z w u : R) : Prop :=
  ∃ b c d a t : R, 1 ≤ 4*a ∧ 2*a ≤ 1 ∧ 0 ≤ t ∧ t ≤ 3 ∧
    small (x-b) u ∧ small (y-(b+c*a+d*a^2)) u ∧
    small (z-(b+c+d)) u ∧ small (w-(b+c*t+d*t^2)) u

theorem predict {x y z w u : R} (h : window x y z w u)
    (l : small x u) (m : small y u) (r : small z u) : small w (399*u) := by
  obtain ⟨b,c,d,a,t,ha,ha',ht,ht',p,q,s,e⟩ := h
  unfold small at l m r p q s e ⊢
  have bnd := polynomial (b:=b) (c:=c) (d:=d) (u:=u) ha ha' ht ht'
    (by unfold small; grind) (by unfold small; grind) (by unfold small; grind)
  unfold small at bnd
  grind

/-- A mesh with stride u. At node i the two nonnegative capped totals
    are in cells j,k with the same ten low bits. -/
def sameBits (w u : R) : Prop :=
  ∃ (S : Nat → R) (j k : Nat) (x y : R),
    (∀ m n, m ≤ n → S m ≤ S n) ∧ (∀ m, S (m+1024) = S m + 1024*u) ∧
    S j ≤ x ∧ x ≤ S j + u ∧ S k ≤ y ∧ y ≤ S k + u ∧
    j % 1024 = k % 1024 ∧ w = x-y

theorem unwrap {w u : R} (hu : 0 < u) (h : sameBits w u)
    (p : small w (399*u)) : small w u := by
  obtain ⟨S,j,k,x,y,mono,jump,hx,hx',hy,hy',code,e⟩ := h
  unfold small at p ⊢
  by_cases hj : j = k
  · subst j; grind
  by_cases lt : j < k
  · have b := mono (j+1024) k (by omega)
    rw [jump] at b
    grind
  · have b := mono (k+1024) j (by omega)
    rw [jump] at b
    grind

/-- The diameter guarantee for every length N. The first two positive
    nodes are controlled by the density bound at the origin. -/
theorem diameter (x u : Nat → R) (N : Nat)
    (mono : ∀ i j, i ≤ j → j ≤ N → u i ≤ u j)
    (start : ∀ i, i ≤ N → i ≤ 2 → small (x i) (u i))
    (pos : ∀ i, 3 ≤ i → i ≤ N → 0 < u i)
    (bits : ∀ i, 3 ≤ i → i ≤ N → sameBits (x i) (u i))
    (localFit : ∀ i, i+3 ≤ N →
      window (x i) (x (i+1)) (x (i+2)) (x (i+3)) (u (i+3))) :
    ∀ i, i ≤ N → small (x i) (u i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases low : i ≤ 2
    · exact start i hi low
    have prev : ∀ j, j < i → small (x j) (u i) := by
      intro j hj
      have a := ih j hj (by omega)
      have b := mono j i (by omega) hi
      unfold small at a ⊢
      grind
    apply unwrap (pos i (by omega) hi) (bits i (by omega) hi)
    have fit := localFit (i-3) (by omega)
    rw [show i-3+3 = i by omega] at fit
    exact predict fit (prev _ (by omega)) (prev _ (by omega)) (prev _ (by omega))

end Hank.Caps

#print axioms Hank.Caps.product
#print axioms Hank.Caps.polynomial
#print axioms Hank.Caps.predict
#print axioms Hank.Caps.unwrap
#print axioms Hank.Caps.diameter

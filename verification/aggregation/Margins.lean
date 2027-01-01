import Std

set_option autoImplicit false

namespace Hank.Margins
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Last tenth of the year. Given the integrated speed and the
    discount envelope, both consumption errors are below 0.01. -/
theorem lastWindow (H c : R) (hu : H ≤ 284/100)
    (ha : H-356/10000 ≤ 4*(1001/1000)*c)
    (hb : 4*c ≤ (1001/1000)*(H+356/10000)) :
    -1/100 < c-H/4 ∧ c-H/4 < 1/100 := by
  grind

/-- The affine upper bound treats employment and unemployment
    together. The unemployed mass need not have a density. -/
theorem chord (H i u : R) (hl : 208/100 ≤ H) (hh : H ≤ 284/100)
    (hi : i = 0 ∨ i = 1) (hu : H*u = 4*i) :
    208/100*(284/100)*u ≤ 4*(284/100+208/100*i-H) := by
  have hp := OrderedRing.mul_nonneg (show 0 ≤ H-208/100 by grind)
    (show 0 ≤ 284/100-H by grind)
  have hq := OrderedRing.mul_nonneg (show 0 ≤ H by grind)
    (show 0 ≤ 284/100-H by grind)
  apply Classical.byContradiction
  intro bad
  have h := OrderedRing.mul_pos (show 0 < H by grind)
    (show 0 < 208/100*(284/100)*u-4*(284/100+208/100*i-H) by grind)
  rcases hi with hi | hi <;> subst i <;> grind

/-- Apply monotonicity and linearity of the population integral
    only to the two bounded measurable functions in the chord. -/
theorem population {Ω : Type} (H i u : Ω → R)
    (hl : ∀ x, 208/100 ≤ H x) (hh : ∀ x, H x ≤ 284/100)
    (hi : ∀ x, i x = 0 ∨ i x = 1) (hu : ∀ x, H x*u x = 4*i x)
    (avg : (Ω → R) → R)
    (mean : avg H = 5/2) (share : avg i = 9/10)
    (integrate : ∀ a b c d : R, (∀ x, a*u x ≤ b + c*i x + d*H x) →
      a*avg u ≤ b + c*avg i + d*avg H) :
    avg u < 1498/1000 := by
  have h := integrate (208/100*(284/100)) (4*(284/100)) (4*(208/100)) (-4)
    (by
      intro x
      have := chord (H x) (i x) (u x) (hl x) (hh x) (hi x) (hu x)
      grind)
  grind

/-- Earnings after a switch. inv is the reciprocal of employed
    consumption. No ordering of the two consumptions is imposed. -/
theorem velocity (H c u inv k A C r b : R)
    (hu : H ≤ 284/100)
    (ha : H-356/10000 ≤ 4*(1001/1000)*u)
    (hb : 4*c ≤ (1001/1000)*(H+356/10000))
    (hc : c ≤ 711/1000) (hi : 0 < inv) (he : c*inv = 1)
    (hk : 0 ≤ k) (hk' : k ≤ 223/1000)
    (hA : A ≤ 1518/1000) (hC : 602/1000 ≤ C)
    (hr : r ≤ 52/1000) (hb' : b ≤ 338/1000) :
    15/100 < (C-r-b)*(10/9) + k*(inv-A*(10/9)) + u-c := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right hc (show 0 ≤ inv by grind)
  have g := OrderedRing.mul_le_mul_of_nonneg_left
    (show 1000/711-1518/1000*(10/9) ≤ inv-A*(10/9) by grind) hk
  grind

/-- For the normalized household, the given conditional marginal bounds
    imply a valid V interval, strict interiority, and an upper barrier.
    z is the scaled inverse original consumption x/V. -/
theorem normalized (v x z : R)
    (hv : (68/100)^2 ≤ (4*v)^2*(100201/100000))
    (hw : (4*v)^2 ≤ (127/100)^2*(100201/100000))
    (hp : 0 < v) (hx : 0 ≤ x) (ht : 245/100*x ≤ 1)
    (hz : v*z = x) (hs : 0 ≤ z) :
    169/1000 < v ∧ v < 318/1000 ∧
    1-v-15/10*x > 0 ∧
    384/1000*x + 238/1000*x*z - v ≤ 55/100*x ∧
    1054/1000*(1+x*(55/100-15/10*(48/1000))) < 127/100 := by
  have l : 169/1000 < v := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_nonneg (show 0 ≤ 169/1000-v by grind)
      (show 0 ≤ 169/1000+v by grind)
    grind
  have u : v < 318/1000 := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_nonneg (show 0 ≤ v-318/1000 by grind)
      (show 0 ≤ 318/1000+v by grind)
    grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (show 169/1000 ≤ v by grind) hs
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (show z ≤ 1000/414 by grind) hx
  grind

/-- An invariant complex relative disk, real contraction, and the
    width needed to approximate the divided difference at x = 0. -/
theorem tube :
    (1054/1000 : R)*(318/1000+238/1000*(409/1000)^2*(1000/169)) < 86/100*(68/100) ∧
    (1054/1000 : R)*(4/10*(3/1000) +
      238/1000*((3/1000)*(2*(409/1000)+3/1000)+(409/1000)^2*(1/10))
        *(1000/169)*(10/9)+318/1000*(1/10)) < 68/1000 ∧
    (318/1000 : R)*(11/10) < 35/100 ∧
    (1 : R) < (66/10)*(169/1000)*(9/10) ∧
    (100/245 : R)*(1007/1000-1)*(1/2) < 15/10000 := by
  grind

/-- Sum of the two translated components and the perturbation
    cancellations on any affine wealth cell. -/
theorem translate (s a b h m₀ m₁ m₂ : R)
    (ha : 98/100*a = 1-3/100*s^2)
    (h₀ : m₀ = 0) (h₁ : m₁ = 0) (h₂ : m₂ = 0) :
    98/100*a+2*(1/100)*(3/2)*s^2 = 1 ∧
    b*m₀ + h*m₁ = 0 ∧ b^2*m₀ + 2*b*h*m₁ + h^2*m₂ = 0 := by
  grind

end Hank.Margins

#print axioms Hank.Margins.lastWindow
#print axioms Hank.Margins.chord
#print axioms Hank.Margins.population
#print axioms Hank.Margins.velocity
#print axioms Hank.Margins.normalized
#print axioms Hank.Margins.tube
#print axioms Hank.Margins.translate

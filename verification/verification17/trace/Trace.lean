import Std

set_option autoImplicit false

namespace Hank.Trace
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : R}

/-- Convert the drift of the boundary marginal into the square of the
root coefficient. f = 1/b², q = 1/c_E², d = 1/b, v is the variance. -/
theorem root (hf : f*b^2 = 1) (hd : d*b = 1)
    (ha : a = l*(f-q)-r*f+2*m*d^3-3*v*d^4) :
    b^3*a = l*b*(1-b^2*q)-r*b+2*m-3*v*d := by
  have hx := congrArg (fun t => (t:R)^3) hd
  have hy := congrArg (fun t => t*b*(l-r)) hf
  have hz := congrArg (fun t => t*(2*m-3*v*d)) hx
  have hw := congrArg (fun t => t*b^3) ha
  grind

/-- Moving from the candidate velocity to the actual velocity in the
Itô drift after multiplying by (b+g*x)^3. t is (c-b)/x. -/
theorem drift (hs : s = r*x/2-t/2)
    (ha : a = e-2*g*s) (hb : b = e-r*g*x+g^2) (hg : 0 ≤ g) :
    a = b+g*(t-g) ∧ (g ≤ t → b ≤ a) ∧ (t ≤ g → a ≤ b) := by
  have h₁ := congrArg (fun z => z*g) hs
  have h₂ : a = b+g*(t-g) := by grind
  refine ⟨h₂, ?_, ?_⟩
  · intro h
    have hp := OrderedRing.mul_nonneg hg (show 0 ≤ t-g by grind)
    grind
  · intro h
    have hp := OrderedRing.mul_nonneg hg (show 0 ≤ g-t by grind)
    grind

/-- The good patch stays above the threshold. d is current root wealth. -/
theorem patch (hx : 0 ≤ x) (he : 0 ≤ e)
    (ht : u ≤ (1-2*e)*x)
    (hd : x-d ≤ (1+e)*u) :
    e*x ≤ d := by
  have hp := OrderedRing.mul_nonneg he he
  have hq := OrderedRing.mul_nonneg hp hx
  have hr := OrderedRing.mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+e by grind)
  grind

/-- Quotient derivative cancellation. y is root consumption, z its
derivative in x, w the derivative of (y-b)/x. -/
theorem cancel (hx : 0 ≤ x) (hz : g-e ≤ z ∧ z ≤ g+e)
    (hy : (g-e)*x ≤ y-b ∧ y-b ≤ (g+e)*x)
    (hw : x^2*w = x*z-(y-b)) :
    -(2*e*x) ≤ x^2*w ∧ x^2*w ≤ 2*e*x := by
  have hp := OrderedRing.mul_le_mul_of_nonneg_right hz.1 hx
  have hq := OrderedRing.mul_le_mul_of_nonneg_right hz.2 hx
  grind

/-- Positive part comparison for the capped lower policy. -/
theorem capped (hr : 0 ≤ r) (hy : 0 ≤ y) (hw : 0 < w)
    (hc : c ≤ b+y-w/100) (hi : w*d = w*r*y+b+y-c) :
    1/100 ≤ d := by
  have hp := OrderedRing.mul_nonneg hr hy
  have hq := OrderedRing.mul_nonneg (show 0 ≤ w by grind) hp
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hw).mp
  grind

/-- Both monotone ratio bounds used before the terminal date. -/
theorem strip (ha : b+y-w/100 ≤ c) (hb : c ≤ b+y+w/4)
    (hw : 0 < w) (hr : 0 ≤ r) (hu : r ≤ 52/1000)
    (hy : 0 ≤ y) (hv : y ≤ 24/1000)
    (hi : w*d = w*r*y+b+y-c) :
    -(1/4) ≤ d ∧ d ≤ 113/10000 := by
  have hp := OrderedRing.mul_nonneg hr hy
  have hh : 0 ≤ w := by grind
  have hq := OrderedRing.mul_nonneg hh hp
  have hz := OrderedRing.mul_le_mul_of_nonneg_left hv hr
  have hv' := OrderedRing.mul_le_mul_of_nonneg_left
    (show r*y ≤ 113/10000-1/100 by grind) hh
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hw).mp
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hw).mp
    grind

/-- Integrated inequalities keep this entire strip away from both
stopping boundaries until the terminal date. -/
theorem stay (hx : 11/1000 ≤ x) (hy : x ≤ 23/1000) (hh : h ≤ 4/100)
    (hl : x-h/4 ≤ y) (hu : y ≤ x+113/10000*h) :
    0 < y ∧ y < 24/1000 := by
  grind

/-- Width times density times survival yields a positive jump size. -/
theorem packet (hw : 48/100000 ≤ 1054/1000*w)
    (hm : 1/1000*w ≤ m) (hp : 16/100 ≤ p) (hj : p*m ≤ j) :
    72/1000000000 < j := by
  have hq := OrderedRing.mul_le_mul_of_nonneg_right hp (show 0 ≤ m by grind)
  grind

/-- Removing a survival discount for a nonnegative arrival measure. -/
theorem arrivals (ha : (1-l)*u ≤ a) (hb : a ≤ u+e) :
    u-a ≤ l*u ∧ a-u ≤ e := by
  grind

/-- An upper bound on weighted exits gives a lower bound on the change of atom size. -/
theorem balance (hd : y-x = a-b) (hm : w*b ≤ m)
    (ha : w*a = n) :
    n-m ≤ w*(y-x) := by
  have hh := congrArg (fun t => t*w) hd
  grind

/-- A bounded occupation estimate plus measurement error. -/
theorem certify (hw : 0 ≤ w) (hy : y ≤ x)
    (ha : z ≤ w*y+e) (hb : w*x ≤ d) :
    z ≤ d+e := by
  have hp := OrderedRing.mul_le_mul_of_nonneg_left hy hw
  grind

/-- The smoothed minimum at time w has radical d.
Its wealth slope is nonnegative and its truncation error is small. -/
theorem smooth (hd : 0 < d) (hl : x-y ≤ d) (hr : y-x ≤ d)
    (hb : d ≤ y-x+e ∨ d ≤ x-y+e)
    (hu : 2*u = x+y-d) (hs : 2*d*s = d-x+y) :
    (u ≤ x ∧ u ≤ y) ∧ (x-e/2 ≤ u ∨ y-e/2 ≤ u) ∧
    (0 ≤ s ∧ s ≤ 1) := by
  have hp : 0 < 2*d := by grind
  refine ⟨by grind, by grind, ?_, ?_⟩
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
    grind

/-- Forecast loss after integration of private switches and public
fluctuations. x is the square root of time to liquidation. -/
theorem forecast (hx : 0 ≤ x) (hs : s ≤ x/5)
    (hb : b ≤ 46/10000*x)
    (hd : d ≤ (56*(b+x/20)+21/10*(18/10)*s)/300) :
    d ≤ 128/10000*x := by
  grind

end Hank.Trace

#print axioms Hank.Trace.root
#print axioms Hank.Trace.drift
#print axioms Hank.Trace.patch
#print axioms Hank.Trace.cancel
#print axioms Hank.Trace.capped
#print axioms Hank.Trace.strip
#print axioms Hank.Trace.stay
#print axioms Hank.Trace.packet
#print axioms Hank.Trace.arrivals
#print axioms Hank.Trace.balance
#print axioms Hank.Trace.certify
#print axioms Hank.Trace.smooth
#print axioms Hank.Trace.forecast

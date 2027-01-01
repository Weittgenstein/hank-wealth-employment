import Std

set_option autoImplicit false

namespace Hank.Direction
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z B D M J : R}

/-- Two multiplicands with positive lower bounds. -/
theorem rect (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x ∧ x ≤ c)
    (hy : b ≤ y ∧ y ≤ d) :
    a*b ≤ x*y ∧ x*y ≤ c*d := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hy.1 ha
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ y by grind)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ x by grind)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hx.2 (show 0 ≤ d by grind)
  grind

/-- Discount d and b imply a box for beta, the Q-to-c sensitivity at zero. -/
theorem sensitive (hd : 99799/100000 ≤ d ∧ d ≤ 100201/100000)
    (hb : 33/100 ≤ b ∧ b ≤ 338/1000) (he : 2*d*e = b^3) :
    179/10000 < e ∧ e < 194/10000 := by
  have h₁ : 0 ≤ (33/100 : R) := by grind
  have h₂ := rect h₁ h₁ hb hb
  have h₃ := rect (show 0 ≤ (33/100 : R)*(33/100) by grind) h₁ h₂ hb
  have h₄ : 0 < 2*d := by grind
  constructor <;> apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left h₄).mp <;> grind

/-- A uniform cube bound for short unemployment spells. -/
theorem cube (hs : 0 ≤ s ∧ s ≤ 1/100000)
    (hb : 33/100 ≤ b ∧ b ≤ 338/1000)
    (hc : b ≤ c ∧ c ≤ b+2*s) :
    b^3 ≤ c^3 ∧ c^3 ≤ b^3+69/100*s := by
  have h₁ : 0 ≤ (33/100 : R) := by grind
  have h₂ : 33/100 ≤ c ∧ c ≤ (339/1000 : R) := by grind
  have h₃ := rect h₁ h₁ h₂ h₂
  have h₄ := rect h₁ h₁ h₂ hb
  have h₅ := rect h₁ h₁ hb hb
  have h₆ := rect (show 0 ≤ (0 : R) by grind) (show 0 ≤ (0 : R) by grind)
    (show 0 ≤ c-b ∧ c-b ≤ 2*s by grind)
    (show 0 ≤ c*c+c*b+b*b ∧ c*c+c*b+b*b ≤ (345/1000 : R) by grind)
  grind

/-- A secant bound without selecting a point of differentiation.
u equals x^2*y^2 divided by d*B*(x+y). -/
theorem squeeze (hx : 0 ≤ x) (hy : x ≤ y) (hu : d*B*(x+y)*u = x^2*y^2)
    (hp : 0 < x+y) :
    x^3 ≤ 2*d*B*u ∧ 2*d*B*u ≤ y^3 := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 2*y+x by grind)
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 2*x+y by grind)
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ x^2 from OrderedRing.sq_nonneg) h₁
  have h₄ := OrderedRing.mul_nonneg (show 0 ≤ y^2 from OrderedRing.sq_nonneg) h₂
  constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp <;> grind

/-- The actual price-discounted inverse square difference M recovers
the consumption increment, also when both endpoints coincide. -/
theorem secant (hx : 0 < x) (hy : 0 < y)
    (hm : x^2*y^2*M = d*(y^2-x^2)) (hu : d*B*(x+y)*u = x^2*y^2) :
    B*u*M = y-x := by
  have h₁ := congrArg (fun w => B*u*w) hm
  have h₂ := congrArg (fun w => w*(y-x)) hu
  have h₃ : 0 < x^2*y^2 := by
    have h := OrderedRing.mul_pos (OrderedRing.mul_pos hx hx) (OrderedRing.mul_pos hy hy)
    grind
  apply Std.le_antisymm <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left h₃).mp <;> grind

/-- The interval cut has length t=u-beta/B, not u-beta.
Recover the exact residual and bound the squared norm of its integration kernel. -/
theorem narrow (hd : 99799/100000 ≤ d ∧ d ≤ 100201/100000)
    (hr : 1 ≤ B ∧ B ≤ 1054/1000)
    (hs : 0 ≤ s ∧ s ≤ 1/100000) (hb : 33/100 ≤ b ∧ b ≤ 338/1000)
    (hx : b ≤ x) (hy : x ≤ y ∧ y ≤ b+2*s)
    (he : 2*d*e = b^3) (hm : x^2*y^2*M = d*(y^2-x^2))
    (hu : d*B*(x+y)*u = x^2*y^2) (ht : B*t = B*u-e) :
    (0 ≤ t ∧ t ≤ 35/100*s) ∧ B^2*t ≤ B^2*(35/100*s) ∧
    B^2*(35/100*s) ≤ 389/1000*s ∧ y-x-e*M = B*t*M := by
  have h₁ := cube hs hb (show b ≤ x ∧ x ≤ b+2*s by grind)
  have h₂ := cube hs hb (show b ≤ y ∧ y ≤ b+2*s by grind)
  have h₃ := squeeze (show 0 ≤ x by grind) hy.1 hu (by grind)
  have h₄ := secant (show 0 < x by grind) (show 0 < y by grind) hm hu
  have h₅ := congrArg (fun w => 2*d*w) ht
  have h₆ : 0 < 2*d*B := OrderedRing.mul_pos (by grind) (by grind)
  have h₇ := OrderedRing.mul_nonneg (show 0 ≤ 2*d-199/100 by grind) hs.1
  have h₈ := OrderedRing.mul_nonneg (show 0 ≤ B-1 by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ 2*d by grind) hs.1)
  have h₉ : 0 ≤ t ∧ t ≤ 35/100*s := by
    constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left h₆).mp <;> grind
  have h₁₀ := rect (show 0 ≤ (1 : R) by grind) (show 0 ≤ (1 : R) by grind) hr hr
  have h₁₁ := OrderedRing.mul_le_mul_of_nonneg_right h₁₀.2 hs.1
  have h₁₂ := congrArg (fun w => w*M) ht
  have h₁₃ := OrderedRing.mul_le_mul_of_nonneg_left h₉.2 (show 0 ≤ B^2 from OrderedRing.sq_nonneg)
  exact ⟨h₉,h₁₃,by grind,by grind⟩

/-- The whole line segment, including both endpoints. j and k are
manager numerators. m,n are their denominators, t is the interpolation
weight and r is any chosen orientation. -/
theorem blend (ht : 0 ≤ t ∧ t ≤ 1) (hm : 1 ≤ m ∧ m ≤ 295/100)
    (hn : 1 ≤ n ∧ n ≤ 295/100)
    (hj : -(3/10)*m ≤ j ∧ j ≤ 3/10*m)
    (hk : -(3/10)*n ≤ k ∧ k ≤ 3/10*n)
    (ho : 1/10000 ≤ r*j ∧ 1/10000 ≤ r*k)
    (hd : d = (1-t)*m+t*n) (hjj : J = (1-t)*j+t*k) (hp : d*p = J) :
    (1 ≤ d ∧ d ≤ 295/100) ∧ (-(3/10) ≤ p ∧ p ≤ 3/10) ∧ 1/10000 ≤ r*J := by
  have h₀ : 0 ≤ 1-t := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hm.1 h₀
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hn.1 ht.1
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hm.2 h₀
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hn.2 ht.1
  have h₅ : 1 ≤ d ∧ d ≤ 295/100 := by grind
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left hj.1 h₀
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_left hk.1 ht.1
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_left hj.2 h₀
  have h₉ := OrderedRing.mul_le_mul_of_nonneg_left hk.2 ht.1
  have h₁₀ := OrderedRing.mul_le_mul_of_nonneg_left ho.1 h₀
  have h₁₁ := OrderedRing.mul_le_mul_of_nonneg_left ho.2 ht.1
  have h₁₂ := congrArg (fun v => r*v) hjj
  refine ⟨h₅,?_,by grind⟩
  constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < d by grind)).mp <;> grind

/-- Consequences of the goods equation, with gamma=2Y-C-.1. -/
theorem goods (hc : 603/1000 ≤ c ∧ c ≤ 634/1000)
    (hp : -(3/10) ≤ p ∧ p ≤ 3/10)
    (hy : 0 < y) (hg : y^2 = y*(c+1/10)+p^2/200) (hw : w = 2*y-c-1/10) :
    (703/1000 ≤ y ∧ y ≤ 735/1000) ∧
    (703/1000 ≤ w ∧ w ≤ 736/1000) ∧ 998/1000*w ≤ c+1/10 := by
  have h₁ : 0 ≤ p^2 := OrderedRing.sq_nonneg
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ 3/10-p by grind) (show 0 ≤ 3/10+p by grind)
  have h₃ : 0 ≤ y-c-1/10 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hy).mp
    grind
  have h₄ := OrderedRing.mul_nonneg (show 0 ≤ y-703/1000 by grind) h₃
  have h₅ : y-c-1/10 ≤ 65/100000 := by grind
  grind

/-- Clear both raw differentials with a=dp, e=dC, v=dY, f=dpi.
No cancellation by p, which could vanish in this lemma. -/
theorem derivative (hy : 0 < y) (hg : y^2 = y*(c+1/10)+p^2/200)
    (hv : (2*y-c-1/10)*v = y*e+p*a/100)
    (hf : 100*y^2*f = y*a-p*v) :
    100*y*(2*y-c-1/10)*f = (c+1/10)*a-p*e := by
  have h₁ := congrArg (fun w => 2*a*w) hg
  have h₂ := congrArg (fun w => p*w) hv
  have h₃ := congrArg (fun w => (2*y-c-1/10)*w) hf
  apply Std.le_antisymm <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hy).mp <;> grind

/-- q is oriented p, a is oriented dp. The two cases have distinct signs. -/
theorem margins (hw : 703/1000 ≤ w ∧ w ≤ 736/1000)
    (hc : 998/1000*w ≤ c+1/10)
    (he : 179/10000 < e ∧ e < 194/10000)
    (hd : 99799/100000 ≤ d ∧ d ≤ 100201/100000)
    (hm : 1 ≤ m ∧ m ≤ 295/100) (hq : 0 < q)
    (hv : w*v = (c+1/10)*a-q*e) :
    (a = 0 → v < -(24/1000)*q) ∧ (d*m*a = q → 30/100*q < v) := by
  have h₀ : 0 < w := by grind
  have h₁ := OrderedRing.mul_pos hq (show 0 < e-24/1000*w by grind)
  have h₂ := OrderedRing.mul_pos hq (show 0 < 28/1000*w-e by grind)
  have h₃ := rect (show 0 ≤ (99799/100000 : R) by grind)
    (show 0 ≤ (1 : R) by grind) hd hm
  constructor
  · intro h
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left h₀).mp
    rw [h] at hv
    grind
  · intro h
    have h₄ : 0 < a := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < d*m by grind)).mp
      grind
    have h₅ := OrderedRing.mul_le_mul_of_nonneg_right hc (show 0 ≤ a by grind)
    have h₆ := OrderedRing.mul_le_mul_of_nonneg_right h₃.2 (show 0 ≤ a by grind)
    have h₇ := OrderedRing.mul_le_mul_of_nonneg_left
      (show q ≤ 296/100*a by grind) (show 0 ≤ w by grind)
    have h₈ := OrderedRing.mul_pos h₀ hq
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left h₀).mp
    grind

/-- Convert the multiplier inequalities into uniform bounds on the actual
inflation differential. r has already been absorbed into q and f. -/
theorem signal (hy : 0 < y ∧ y ≤ 735/1000)
    (hm : 1 ≤ m ∧ m ≤ 295/100)
    (hg : 1/10000 ≤ m*q) :
    (100*y*f < -(24/1000)*q → f < -(1/100000000)) ∧
    (30/100*q < 100*y*f → 13/100000000 < f) := by
  have h₀ : 0 < m := by grind
  have h₁ : 33/1000000 < q := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left h₀).mp
    grind
  have h₂ : 0 < 100*y := by grind
  constructor <;> intro h <;> apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left h₂).mp <;> grind

/-- The linearized public equations on the line segment give a signed
lower bound with r=1 or r=-1. Actual-rate objective fixes p. With equal
shareholders, dmu=-1/d and dJ=0 imply d*m*a=p. -/
theorem direction (hc : 603/1000 ≤ c ∧ c ≤ 634/1000)
    (hp : -(3/10) ≤ p ∧ p ≤ 3/10) (hm : 1 ≤ m ∧ m ≤ 295/100)
    (hj : 1/10000 ≤ r*J) (hn : m*p = J)
    (hd : 99799/100000 ≤ d ∧ d ≤ 100201/100000)
    (hb : 33/100 ≤ b ∧ b ≤ 338/1000) (he : 2*d*e = b^3)
    (hy : 0 < y) (hg : y^2 = y*(c+1/10)+p^2/200)
    (hv : (2*y-c-1/10)*v = y*e+p*a/100)
    (hf : 100*y^2*f = y*a-p*v) :
    (a = 0 → r*f < -(1/100000000)) ∧
    (d*m*a = p → 13/100000000 < r*f) := by
  let w := 2*y-c-1/10
  have he' := sensitive hd hb he
  obtain ⟨hy',hw,hc'⟩ := goods hc hp hy hg (show w = 2*y-c-1/10 from rfl)
  have h₀ : 0 < m := by grind
  have h₁ : 1/10000 ≤ m*(r*p) := by rw [←hn] at hj; grind
  have h₂ : 0 < r*p := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left h₀).mp
    grind
  have h₃ := congrArg (fun z => r*z) (derivative hy hg hv hf)
  have h₄ : w*(100*y*(r*f)) = (c+1/10)*(r*a)-(r*p)*e := by unfold w; grind
  have h₅ := margins hw hc' he' hd hm h₂ h₄
  have h₆ : 0 < y ∧ y ≤ 735/1000 := ⟨hy, hy'.2⟩
  have h₇ := signal (f := r*f) h₆ hm h₁
  constructor
  · intro h
    have h₈ := h₅.1 (show r*a = 0 by rw [h]; grind)
    exact h₇.1 h₈
  · intro h
    have h₈ := h₅.2 (show d*m*(r*a) = r*p by rw [←h]; grind)
    exact h₇.2 h₈

/-- Endpoint bounds and the two linearized clearing identities suffice.
l,n are endpoint manager weights. u is the weight differential, so
m*a+p*u=0 expresses the derivative of J=mp with J fixed. -/
theorem segment (ht : 0 ≤ t ∧ t ≤ 1)
    (hl : 1 ≤ l ∧ l ≤ 295/100) (hn : 1 ≤ n ∧ n ≤ 295/100)
    (hj : -(3/10)*l ≤ j ∧ j ≤ 3/10*l)
    (hk : -(3/10)*n ≤ k ∧ k ≤ 3/10*n)
    (ho : 1/10000 ≤ r*j ∧ 1/10000 ≤ r*k)
    (hm : m = (1-t)*l+t*n) (hjj : J = (1-t)*j+t*k) (hp : m*p = J)
    (hx : 603/1000 ≤ x ∧ x ≤ 634/1000)
    (hz : 603/1000 ≤ z ∧ z ≤ 634/1000) (hc : c = (1-t)*x+t*z)
    (hd : 99799/100000 ≤ d ∧ d ≤ 100201/100000)
    (hb : 33/100 ≤ b ∧ b ≤ 338/1000) (he : 2*d*e = b^3)
    (hy : 0 < y) (hg : y^2 = y*(c+1/10)+p^2/200)
    (ha : m*a+p*u = 0) (hv : (2*y-c-1/10)*v = y*e+p*a/100)
    (hf : 100*y^2*f = y*a-p*v) :
    (u = 0 → r*f < -(1/100000000)) ∧
    (d*u = -1 → 13/100000000 < r*f) := by
  obtain ⟨hm',hp',hj'⟩ := blend ht hl hn hj hk ho hm hjj hp
  have hc' : 603/1000 ≤ c ∧ c ≤ 634/1000 := by
    have h₀ : 0 ≤ 1-t := by grind
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hx.1 h₀
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hz.1 ht.1
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hx.2 h₀
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hz.2 ht.1
    grind
  have h₁ := direction hc' hp' hm' hj' hp hd hb he hy hg hv hf
  constructor
  · intro h
    apply h₁.1
    rw [h] at ha
    have h₂ : 0 < m := by grind
    apply Std.le_antisymm <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left h₂).mp <;> grind
  · intro h
    apply h₁.2
    have h₂ := congrArg (fun w => d*w) ha
    have h₃ := congrArg (fun w => p*w) h
    grind

/-- Cost of the drift and quadratic variation of the benefit process,
together with the interest correction. -/
theorem noise (hb : 33/100 ≤ b)
    (hr : r ≤ 2/1000) (ha : -(3/1000) ≤ a)
    (hs : -(2/1000) ≤ s ∧ s ≤ 2/1000) :
    r*b^2-2*a*b+3*s^2 ≤ 187/1000*b^4 := by
  have h₀ : 0 ≤ b := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hr (show 0 ≤ b^2 from OrderedRing.sq_nonneg)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right ha h₀
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ 2/1000-s by grind) (show 0 ≤ 2/1000+s by grind)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hb h₀
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right hb (show 0 ≤ b^2 from OrderedRing.sq_nonneg)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right hb
    (OrderedRing.mul_nonneg h₀ (show 0 ≤ b^2 from OrderedRing.sq_nonneg))
  grind

/-- Complete zero-wealth source after multiplying by b^4.
c is employed consumption at zero and q=c^(-2). -/
theorem drift (hb : 33/100 ≤ b ∧ b ≤ 338/1000) (hc : 363/1000 ≤ c)
    (hr : r ≤ 2/1000) (ha : -(3/1000) ≤ a)
    (hs : -(2/1000) ≤ s ∧ s ≤ 2/1000) (hd : 99799/100000 ≤ d)
    (hq : c^2*q = 1)
    (hl : b^4*l = d*(9/5*(b^2-b^4*q)-r*b^2+2*a*b-3*s^2)) :
    19/10 < l := by
  have h₀ := noise hb.1 hr ha hs
  have h₁ := rect (show 0 ≤ (33/100 : R) by grind)
    (show 0 ≤ (33/100 : R) by grind) hb hb
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ c-363/1000 by grind) (show 0 ≤ c+363/1000 by grind)
  have h₃ : q ≤ 759/100 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < c^2 by grind)).mp
    grind
  have h₄ : 0 < b^4 := by
    have h := OrderedRing.mul_pos (show 0 < b*b by grind) (show 0 < b*b by grind)
    grind
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left h₃ (show 0 ≤ b^4 by grind)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left
    (show 8753/1000*b^2 ≤ 1 by grind) (show 0 ≤ b^2 from OrderedRing.sq_nonneg)
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_left
    (show 1906/1000*b^4 ≤ 9/5*(b^2-b^4*q)-r*b^2+2*a*b-3*s^2 by grind)
    (show 0 ≤ d by grind)
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_right hd (show 0 ≤ b^4 by grind)
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left h₄).mp
  grind

/-- For a=s*sqrt(x), b=s*sqrt(y), express two-sided time separation
in the density coordinate. u denotes the difference of hitting dates. -/
theorem clock (hs : 0 < s) (hx : 1 ≤ x ∧ x ≤ y) (hy : y ≤ 2)
    (ha : 0 ≤ a ∧ a^2 = s^2*x) (hb : 0 ≤ b ∧ b^2 = s^2*y)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hu : l*(b-a) ≤ u ∧ u ≤ m*(b-a)) :
    l*s*(y-x) ≤ 3*u ∧ 2*u ≤ m*s*(y-x) := by
  have h₀ : 0 < s^2 := by
    have h := OrderedRing.mul_pos hs hs
    grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ s^2 from OrderedRing.sq_nonneg)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ s^2 from OrderedRing.sq_nonneg)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hy (show 0 ≤ s^2 from OrderedRing.sq_nonneg)
  have h₄ : s ≤ a := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < a+s by grind)).mp
    grind
  have h₅ : a ≤ b := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < a+b by grind)).mp
    grind
  have h₆ : b ≤ 3/2*s := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < b+3/2*s by grind)).mp
    grind
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right
    (show 2*s ≤ b+a by grind) (show 0 ≤ b-a by grind)
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_right
    (show b+a ≤ 3*s by grind) (show 0 ≤ b-a by grind)
  have h₉ : 2*(b-a) ≤ s*(y-x) ∧ s*(y-x) ≤ 3*(b-a) := by
    constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hs).mp <;> grind
  have h₁₀ := OrderedRing.mul_le_mul_of_nonneg_left h₉.1 hm
  have h₁₁ := OrderedRing.mul_le_mul_of_nonneg_left h₉.2 hl
  grind

/-- Scalar part of the duality estimate. v=sqrt(s), k is the squared
dimension, L=s*v/k. j is integrated pulse energy, w is the full dual
pairing and g its restriction to the event of fixed price orientation.
u stands for the restricted signal norm. -/
theorem dual (hv : 0 < v) (hs : s = v^2) (hk : 0 < k) (hl : k*l = s*v)
    (hj : a*s ≤ k*j) (hw : 19/10*j ≤ w+e)
    (he : k*e ≤ 20*b*s^2) (hg : w ≤ g+c*l)
    (hu : v*g ≤ d*u) (ht : 20*b*s+c*v ≤ a) :
    9/10*a*l ≤ d*u := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hw (show 0 ≤ k by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hg (show 0 ≤ k by grind)
  have h₃ := congrArg (fun w => c*w) hl
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left ht (show 0 ≤ s by rw [hs]; exact OrderedRing.sq_nonneg)
  have h₅ : 9/10*a*s ≤ k*g := by grind
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left h₅ (show 0 ≤ v by grind)
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0 ≤ k by grind)
  have h₈ := congrArg (fun w => a*w) hl
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hk).mp
  grind

/-- p bounds the actual L2 price gap. The annual signal has
weight epsilon/800 and survival at least 1/2. The directional
coefficient is at least 10^(-8) in magnitude. -/
theorem detect (hd : 0 < d) (he : 0 < e) (hl : 0 < l) (ha : 0 < a)
    (hu : 9/10*a*l ≤ d*u)
    (hp : e*u ≤ 160000000000*(p+r))
    (hr : r ≤ e*l*c) (hc : 640000000000*d*c ≤ a) :
    a*e*l ≤ 320000000000*d*p ∧ 0 < p := by
  have h₀ := OrderedRing.mul_pos he hl
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0 ≤ e by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hp (show 0 ≤ d by grind)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hr (show 0 ≤ d by grind)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ e*l by grind)
  have h₅ := OrderedRing.mul_pos ha h₀
  have h₆ : a*e*l ≤ 320000000000*d*p := by grind
  refine ⟨h₆,?_⟩
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hd).mp
  grind

/-- Pulse energy. n is the dimension and x the squared distance.
h denotes the lower clock derivative after division by s.
a=h*integral(D_h^2)/64 with the polynomial pulse in the annual example. -/
theorem pulse (hn : 0 < n) (hs : 0 < s) (hh : 0 < h)
    (hx : n ≤ 64*x) (hj : h*s*x ≤ 255255000000*n^3*j)
    (ha : 64*255255000000*a = h) :
    0 < a ∧ a*s ≤ n^2*j := by
  have h₀ := OrderedRing.mul_pos hh hs
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hx (show 0 ≤ h*s by grind)
  have h₂ := congrArg (fun z => z*s*n) ha
  refine ⟨by grind,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hn).mp
  grind

/-- From squared pulse energy and the dual and norm inequalities to
a positive price gap. i is the initial mixture weight. The two norm
losses c and z account for the discarded event and the final error. -/
theorem transmit (hn : 0 < n) (hv : 0 < v) (hs : s = v^2) (hl : n^2*l = s*v)
    (hh : 0 < h) (hx : n ≤ 64*x) (hj : h*s*x ≤ 255255000000*n^3*j)
    (ha : 64*255255000000*a = h) (hw : 19/10*j ≤ w+e)
    (he : n^2*e ≤ 20*b*s^2) (hg : w ≤ g+c*l) (hu : v*g ≤ d*u)
    (ht : 20*b*s+c*v ≤ a) (hd : 0 < d) (hi : 0 < i)
    (hp : i*u ≤ 160000000000*(p+r)) (hr : r ≤ i*l*z)
    (hz : 640000000000*d*z ≤ a) :
    h*i*s*v ≤ 64*255255000000*320000000000*d*n^2*p ∧ 0 < p := by
  have hk : 0 < n^2 := by
    have h₀ := OrderedRing.mul_pos hn hn
    grind
  have hs' : 0 < s := by
    have h₀ := OrderedRing.mul_pos hv hv
    grind
  have hl' : 0 < l := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hk).mp
    have h₀ := OrderedRing.mul_pos hs' hv
    grind
  obtain ⟨ha',hj'⟩ := pulse hn hs' hh hx hj ha
  have hu' := dual hv hs hk hl hj' hw he hg hu ht
  obtain ⟨h₁,h₂⟩ := detect hd hi hl' ha' hu' hp hr hz
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ n^2 by grind)
  have h₄ := congrArg (fun q => q*a*i) hl
  have h₅ := congrArg (fun q => q*i*s*v) ha
  exact ⟨by grind,h₂⟩

end Hank.Direction

#print axioms Hank.Direction.rect
#print axioms Hank.Direction.sensitive
#print axioms Hank.Direction.cube
#print axioms Hank.Direction.squeeze
#print axioms Hank.Direction.secant
#print axioms Hank.Direction.narrow
#print axioms Hank.Direction.blend
#print axioms Hank.Direction.goods
#print axioms Hank.Direction.derivative
#print axioms Hank.Direction.margins
#print axioms Hank.Direction.signal
#print axioms Hank.Direction.direction
#print axioms Hank.Direction.segment
#print axioms Hank.Direction.noise
#print axioms Hank.Direction.drift
#print axioms Hank.Direction.clock
#print axioms Hank.Direction.dual
#print axioms Hank.Direction.detect
#print axioms Hank.Direction.pulse
#print axioms Hank.Direction.transmit

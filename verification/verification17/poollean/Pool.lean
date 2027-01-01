import Std

set_option autoImplicit false

namespace Hank.Pool
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i j k l m n p q r s t u v w x y z : R}

/-- Rounded endpoints from the two bounds on the diagonal. -/
theorem diagonal (hs : 249/1000 ≤ s) (ht : s ≤ 256/1000)
    (hu : u = 0 ∨ (u = 10/9 ∧ 149/1000 ≤ k ∧ k ≤ 238/1000))
    (hc : (531/1000)^2 ≤ c) (hv : c ≤ (674/1000)^2)
    (hd : d*c = s*(c+9/10*u*k)) :
    0 < d ∧ d ≤ 4721/10000 ∧ ((u = 0 ∧ d ≤ 256/1000) ∨ (u = 10/9 ∧ 3305/10000 ≤ d)) := by
  have hp : 0 < c := by grind
  rcases hu with h₀ | ⟨h₁,h₂,h₃⟩
  · have he : d ≤ s ∧ s ≤ d := by
      constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp <;> grind
    grind
  · have ha := OrderedRing.mul_le_mul_of_nonneg_right hs (show 0 ≤ c+k by grind)
    have hb := OrderedRing.mul_le_mul_of_nonneg_right ht (show 0 ≤ c+k by grind)
    rw [h₁] at hd
    have hl : 3305/10000 ≤ d := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
      grind
    have hh : d ≤ 4721/10000 := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
      grind
    grind

/-- Complete the square with a rational scale, no orthogonality. -/
theorem rankPoint (hd : 0 < d) (ht : d ≤ 4721/10000)
    (hu : u = 0 ∨ (u = 10/9 ∧ 3305/10000 ≤ d)) :
    2*p*(3/8*x*u+x*d) ≤ d*x^2+p^2*(4721/10000+12229/10000*u) := by
  have ha := OrderedRing.mul_nonneg (show 0 ≤ d by grind)
    (show 0 ≤ 4721/10000-d by grind)
  have hb : (d+3/8*u)^2 ≤ d*(4721/10000+12229/10000*u) := by
    rcases hu with h | ⟨h,h₁⟩
    · rw [h]
      grind
    · rw [h]
      grind
  have hc := OrderedRing.mul_le_mul_of_nonneg_left hb
    (show 0 ≤ p^2 from OrderedRing.sq_nonneg)
  have he : 0 ≤ (d*x-p*(d+3/8*u))^2 := OrderedRing.sq_nonneg
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hd).mp
  grind

/-- Shift by .01 before completing the square. The tighter unemployment
bound is indispensable for this version of the pointwise envelope. -/
theorem shiftPoint (hd : 0 < d) (ht : d ≤ 4721/10000)
    (hu : (u = 0 ∧ d ≤ 256/1000) ∨ (u = 10/9 ∧ 3305/10000 ≤ d)) :
    2*p*(3735/10000*x*u+x*d) ≤ (d+1/100)*x^2+p^2*(247/1000+1247/1000*u) := by
  have hb : (d+3735/10000*u)^2 ≤ (d+1/100)*(247/1000+1247/1000*u) := by
    rcases hu with ⟨h,h₁⟩ | ⟨h,h₁⟩
    · have he := OrderedRing.mul_nonneg (show 0 ≤ d by grind)
        (show 0 ≤ 256/1000-d by grind)
      rw [h]
      grind
    · have he := OrderedRing.mul_nonneg (show 0 ≤ d-3305/10000 by grind)
        (show 0 ≤ 4721/10000-d by grind)
      rw [h]
      grind
  have hc := OrderedRing.mul_le_mul_of_nonneg_left hb
    (show 0 ≤ p^2 from OrderedRing.sq_nonneg)
  have he : 0 ≤ ((d+1/100)*x-p*(d+3735/10000*u))^2 := OrderedRing.sq_nonneg
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < d+1/100 by grind)).mp
  grind

/-- Each record is (mass, diagonal, employment weight, variation).
p is a common free scalar. Neither sum of weights is set to one. -/
theorem rankSum (xs : List (R × R × R × R))
    (hr : ∀ z ∈ xs, 0 ≤ z.1 ∧ z.2.1 ≤ 4721/10000 ∧
      2*p*(s*z.2.2.2*z.2.2.1+z.2.2.2*z.2.1) ≤
        (z.2.1+t)*z.2.2.2^2+p^2*(g+h*z.2.2.1)) :
    0 ≤ (xs.map (fun z => z.1*z.2.2.2^2)).sum ∧
    (xs.map (fun z => z.1*z.2.1*z.2.2.2^2)).sum ≤ 4721/10000*(xs.map (fun z => z.1*z.2.2.2^2)).sum ∧
    2*p*(s*(xs.map (fun z => z.1*z.2.2.2*z.2.2.1)).sum+
      (xs.map (fun z => z.1*z.2.2.2*z.2.1)).sum) ≤
      (xs.map (fun z => z.1*z.2.1*z.2.2.2^2)).sum+
      t*(xs.map (fun z => z.1*z.2.2.2^2)).sum+p^2*
      (g*(xs.map (fun z => z.1)).sum+h*(xs.map (fun z => z.1*z.2.2.1)).sum) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | cons v xs ih =>
    obtain ⟨hm,ht,hu⟩ := hr v (List.mem_cons_self ..)
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hu hm
    have h₂ := OrderedRing.mul_nonneg hm (show 0 ≤ v.2.2.2^2 from OrderedRing.sq_nonneg)
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left ht h₂
    obtain ⟨hi₁,hi₂,hi₃⟩ := ih (fun z h => hr z (List.mem_cons_of_mem v h))
    simp only [List.map_cons, List.sum_cons]
    clear hr hu
    constructor
    · grind
    constructor
    · grind
    · grind

/-- Maximize over p by taking p = (3/8*a+b)/1.695. -/
theorem rankCost (hm : m ≤ 1) (hu : u ≤ 1) (hx : 0 ≤ x) (hw : w ≤ 4721/10000*x)
    (hp : 1695/1000*p = 3/8*a+b)
    (he : 2*p*(3/8*a+b) ≤ w+p^2*(4721/10000*m+12229/10000*u)) :
    a*b-w ≤ 13/100*w ∧ 13/100*w ≤ 7/100*x := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left
    (show 4721/10000*m+12229/10000*u ≤ 1695/1000 by grind)
    (show 0 ≤ p^2 from OrderedRing.sq_nonneg)
  have h₂ : 0 ≤ (3/8*a-b)^2 := OrderedRing.sq_nonneg
  have hn : (3/8*a+b)^2 ≤ 1695/1000*w := by
    rw [←hp]
    rw [←hp] at he
    grind
  grind

/-- The oblique correction on a finite population of arbitrary length. -/
theorem oblique (xs : List (R × R × R × R))
    (hr : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 < z.2.1 ∧ z.2.1 ≤ 4721/10000 ∧
      (z.2.2.1 = 0 ∨ (z.2.2.1 = 10/9 ∧ 3305/10000 ≤ z.2.1)))
    (hm : (xs.map (fun z => z.1)).sum ≤ 1)
    (hu : (xs.map (fun z => z.1*z.2.2.1)).sum ≤ 1) :
    (xs.map (fun z => z.1*z.2.2.2*z.2.2.1)).sum*
      (xs.map (fun z => z.1*z.2.2.2*z.2.1)).sum
      -(xs.map (fun z => z.1*z.2.1*z.2.2.2^2)).sum ≤
      7/100*(xs.map (fun z => z.1*z.2.2.2^2)).sum := by
  let p := (3/8*(xs.map (fun z => z.1*z.2.2.2*z.2.2.1)).sum+
      (xs.map (fun z => z.1*z.2.2.2*z.2.1)).sum)*(1000/1695)
  obtain ⟨hx,hw,he⟩ := rankSum (p := p) (s := 3/8) (t := 0)
    (g := 4721/10000) (h := 12229/10000) xs (by
      intro z hz
      obtain ⟨hm,hd,ht,hu⟩ := hr z hz
      refine ⟨hm,ht,?_⟩
      have h' := rankPoint (p := p) (x := z.2.2.2) hd ht hu
      grind)
  have hp : 1695/1000*p = 3/8*(xs.map (fun z => z.1*z.2.2.2*z.2.2.1)).sum+
      (xs.map (fun z => z.1*z.2.2.2*z.2.1)).sum := by
    unfold p
    grind
  obtain ⟨hl,hright⟩ := rankCost hm hu hx hw hp (by grind)
  exact Std.le_trans hl hright

/-- The shifted estimate is a direct .01 cost. The same p is used
at every point of the population. -/
theorem shiftCost (hm : m ≤ 1) (hu : u ≤ 1)
    (hp : 1494/1000*p = 3735/10000*a+b)
    (he : 2*p*(3735/10000*a+b) ≤ w+1/100*x+p^2*(247/1000*m+1247/1000*u)) :
    a*b-w ≤ 1/100*x := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left
    (show 247/1000*m+1247/1000*u ≤ 1494/1000 by grind)
    (show 0 ≤ p^2 from OrderedRing.sq_nonneg)
  have h₂ : 0 ≤ (3735/10000*a-b)^2 := OrderedRing.sq_nonneg
  have hn : (3735/10000*a+b)^2 ≤ 1494/1000*(w+1/100*x) := by
    rw [←hp]
    rw [←hp] at he
    grind
  grind

/-- For a smaller unemployment diagonal, the cost is at most one percent. -/
theorem shifted (xs : List (R × R × R × R))
    (hr : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 < z.2.1 ∧ z.2.1 ≤ 4721/10000 ∧
      ((z.2.2.1 = 0 ∧ z.2.1 ≤ 256/1000) ∨ (z.2.2.1 = 10/9 ∧ 3305/10000 ≤ z.2.1)))
    (hm : (xs.map (fun z => z.1)).sum ≤ 1)
    (hu : (xs.map (fun z => z.1*z.2.2.1)).sum ≤ 1) :
    (xs.map (fun z => z.1*z.2.2.2*z.2.2.1)).sum*
      (xs.map (fun z => z.1*z.2.2.2*z.2.1)).sum
      -(xs.map (fun z => z.1*z.2.1*z.2.2.2^2)).sum ≤
      1/100*(xs.map (fun z => z.1*z.2.2.2^2)).sum := by
  let p := (3735/10000*(xs.map (fun z => z.1*z.2.2.2*z.2.2.1)).sum+
      (xs.map (fun z => z.1*z.2.2.2*z.2.1)).sum)*(1000/1494)
  have he := (rankSum (p := p) (s := 3735/10000) (t := 1/100)
    (g := 247/1000) (h := 1247/1000) xs (by
      intro z hz
      obtain ⟨hm,hd,ht,hu⟩ := hr z hz
      exact ⟨hm,ht,shiftPoint hd ht hu⟩)).2.2
  have hp : 1494/1000*p = 3735/10000*(xs.map (fun z => z.1*z.2.2.2*z.2.2.1)).sum+
      (xs.map (fun z => z.1*z.2.2.2*z.2.1)).sum := by
    unfold p
    grind
  exact shiftCost hm hu hp he

/-- q=1/a and r=1/b. The secant energy is unweighted here. -/
theorem inverse (ha : a*q = 1) (hb : b*r = 1) :
    q*r*(q+r)*(a-b)^2 = (a+b)*(q-r)^2 ∧
    (1+k*q*r)*(a+b) = (a+k*q)+(b+k*r) ∧
    (a*b+k)*(q*r) = 1+k*q*r := by
  have h₁ : q*r*(a-b) = r-q := by
    have h := congrArg (fun t => r*t) ha
    have h' := congrArg (fun t => q*t) hb
    grind
  have h₂ : q*r*(a+b) = r+q := by
    have h := congrArg (fun t => r*t) ha
    have h' := congrArg (fun t => q*t) hb
    grind
  constructor
  · calc
      _ = (a+b)*(q*r*(a-b))^2 := by
        have h := congrArg (fun t => q*r*t*(a-b)^2) h₂
        grind
      _ = _ := by rw [h₁]; grind
  constructor
  · have h := congrArg (fun t => k*t) h₂
    grind
  · calc
      _ = (a*q)*(b*r)+k*q*r := by grind
      _ = _ := by rw [ha,hb]; grind

/-- Lower contribution of an employed household to the energy. -/
theorem tradeoff (ha : 0 < a) (hq : a*q = 1) (hk : 149/1000 ≤ k) :
    771/1000 ≤ a+k*q := by
  have h : 0 ≤ (a-771/2000)^2 := OrderedRing.sq_nonneg
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ha).mp
  have h₁ := congrArg (fun t => k*t) hq
  grind

/-- Both types together. k=0 corresponds to unemployment. d is the
flow discount and u is the weight in the inverse-consumption norm. -/
theorem energy (ha : a*q = 1) (hb : b*r = 1) (hd : 95/100 ≤ d)
    (ht : (149/1000 ≤ k ∧ u = 1 ∧ 363/1000 ≤ a ∧ 363/1000 ≤ b) ∨
          (k = 0 ∧ u = 65/100 ∧ 33/100 ≤ a ∧ 33/100 ≤ b)) :
    (121/100)^2*(u*(q-r))^2 ≤ d*(1+k*q*r)*(q*r*(q+r))*(a-b)^2 := by
  obtain ⟨he,hw,_⟩ := inverse (k := k) ha hb
  have hl : (121/100)^2*u^2 ≤ d*((a+k*q)+(b+k*r)) := by
    rcases ht with ⟨hk,hu,hx,hy⟩ | ⟨hk,hu,hx,hy⟩
    · have h₁ := tradeoff (show 0 < a by grind) ha hk
      have h₂ := tradeoff (show 0 < b by grind) hb hk
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_left
        (show 1542/1000 ≤ (a+k*q)+(b+k*r) by grind) (show 0 ≤ d by grind)
      rw [hu]
      grind
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_left
        (show 66/100 ≤ a+b by grind) (show 0 ≤ d by grind)
      rw [hu,hk]
      grind
  have hl₂ := OrderedRing.mul_le_mul_of_nonneg_right hl
    (show 0 ≤ (q-r)^2 from OrderedRing.sq_nonneg)
  calc
    _ ≤ d*((a+k*q)+(b+k*r))*(q-r)^2 := by grind
    _ = d*(1+k*q*r)*((a+b)*(q-r)^2) := by rw [←hw]; grind
    _ = _ := by rw [←he]; grind

/-- Weighted energy on arbitrary finite records. M can contain path,
time and population weights. No independence premise is required. -/
theorem energySum {I : Type} (xs : List I) (M A B Q V K U D : I → R)
    (hr : ∀ i ∈ xs, 0 ≤ M i ∧ A i * Q i = 1 ∧ B i * V i = 1 ∧ 95/100 ≤ D i ∧
          ((149/1000 ≤ K i ∧ U i = 1 ∧ 363/1000 ≤ A i ∧ 363/1000 ≤ B i) ∨
           (K i = 0 ∧ U i = 65/100 ∧ 33/100 ≤ A i ∧ 33/100 ≤ B i))) :
    (121/100)^2 * (xs.map (fun i => M i * (U i * (Q i - V i))^2)).sum ≤
      (xs.map (fun i => M i * (D i * (1+K i*Q i*V i) *
        (Q i*V i*(Q i+V i)) * (A i-B i)^2))).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | cons i xs ih =>
    obtain ⟨hm,ha,hb,hd,ht⟩ := hr i (List.mem_cons_self ..)
    have hx := OrderedRing.mul_le_mul_of_nonneg_left (energy ha hb hd ht) hm
    have hy := ih (fun z h => hr z (List.mem_cons_of_mem i h))
    simp only [List.map_cons, List.sum_cons]
    clear hr ht
    grind

/-- A reciprocal constrained above by a positive lower consumption bound. -/
theorem recip (ha : 0 < s) (hs : s ≤ a) (hq : a*q = 1) :
    0 < q ∧ s*q ≤ 1 := by
  have hp : 0 < q := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < a by grind)).mp
    grind
  have h := OrderedRing.mul_le_mul_of_nonneg_right hs (Preorder.le_of_lt hp)
  exact ⟨hp,by grind⟩

/-- Clear the denominator of alpha/w, with employment and unemployment bounds. -/
theorem secant (ha : a*q = 1) (hb : b*r = 1)
    (ht : (149/1000 ≤ k ∧ u = 444/100 ∧ 363/1000 ≤ a ∧ 363/1000 ≤ b) ∨
          (k = 0 ∧ u = 747/100 ∧ 33/100 ≤ a ∧ 33/100 ≤ b)) :
    q*r*(q+r) ≤ u^2*(1+k*q*r) := by
  have h : q+r ≤ u^2*(a*b+k) ∧ 0 ≤ q*r := by
    rcases ht with ⟨hk,hu,hx,hy⟩ | ⟨hk,hu,hx,hy⟩
    · obtain ⟨h₁,h₂⟩ := recip (by grind) hx ha
      obtain ⟨h₃,h₄⟩ := recip (by grind) hy hb
      have h₅ := OrderedRing.mul_le_mul_of_nonneg_right hx (show 0 ≤ b by grind)
      rw [hu]
      exact ⟨by grind, OrderedRing.mul_nonneg (by grind) (by grind)⟩
    · obtain ⟨h₁,h₂⟩ := recip (by grind) hx ha
      obtain ⟨h₃,h₄⟩ := recip (by grind) hy hb
      have h₅ := OrderedRing.mul_le_mul_of_nonneg_right hx (show 0 ≤ b by grind)
      rw [hu]
      exact ⟨by grind, OrderedRing.mul_nonneg (by grind) (by grind)⟩
  have h₀ := OrderedRing.mul_le_mul_of_nonneg_left h.1 h.2
  have h₁ := (inverse (k := k) ha hb).2.2
  calc
    _ ≤ q*r*(u^2*(a*b+k)) := h₀
    _ = _ := by rw [←h₁]; grind

/-- The upper root is certified without constructing a square root. -/
theorem root (hq : q^2 ≤ l*q+c) (ht : 0 ≤ t)
    (hb : l^2+4*c ≤ t^2) :
    2*q ≤ l+t := by
  apply Classical.byContradiction
  intro h
  have hv := OrderedRing.mul_pos (show 0 < 2*q-l-t by grind)
    (show 0 < 2*q-l+t by grind)
  grind

/-- Work <= 2.703, spread P=.04, low band radius Z=12.
The witness t=12.56 bounds the discriminant. -/
theorem outside (hw : w ≤ 2703/1000) (hp : p = 4/100) (hz : z = 12)
    (hl : l = 444/100*w+(747/100*40/100+8)*p)
    (hc : c = 655/100*p*(w+40/100*p)) (ha : 0 ≤ w)
    (hq : q^2 ≤ l*q+c) (hy : 121/100*y ≤ q) :
    y < 861/1000*z := by
  rw [hp] at hc hl
  have hh : l ≤ 12441/1000 := by grind
  have hh' : 0 ≤ l := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hh hh'
  have h₂ : l^2+4*c ≤ (1256/100 : R)^2 := by grind
  have h₃ := root hq (by grind) h₂
  grind

/-- Squared norm of the one-quarter relaxation, using the signed
inner product x and the squared norm y of the unrelaxed update. -/
theorem damping (hz : z = 1/4) (hx : x ≤ 82/100) (hy : y ≤ (125/100)^2) :
    (1-z)^2+2*z*(1-z)*x+z^2*y < (99/100)^2 := by
  rw [hz]
  grind


/-- Shifted numerical range eliminates the partition of t. Here
(t,v) are the projection norm and the residual, p is the spread,
r the remainder and n the raw flow norm. -/
theorem tilt (ht : 0 ≤ t) (hv : 0 ≤ v) (hs : t^2+v^2 ≤ 1)
    (hm : m ≤ 19/10) (hr : r ≤ 6422/10000) (hn : n ≤ 125/100)
    (hp : p = 4/100)
    (hx : x ≤ 1054/1000*t*(1/100*t+m*(110/1000*v+246/1000*p)+r)+22/10000*n) :
    x ≤ 745/1000 := by
  have h₀ : 0 ≤ (1-t)^2 := OrderedRing.sq_nonneg
  have h₁ : 0 ≤ v^2 := OrderedRing.sq_nonneg
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show t ≤ 1 by grind) hv
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hm
    (show 0 ≤ 110/1000*v+246/1000*p by grind)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₃ ht
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left hr ht
  have h₆ : 661/1000*t+210/1000*v ≤ 694/1000 := by
    have h : 0 ≤ (210/1000*t-661/1000*v)^2 := OrderedRing.sq_nonneg
    have h' : 0 ≤ (661/1000*t+210/1000*v-694/1000)^2 := OrderedRing.sq_nonneg
    grind
  rw [hp] at h₄ hx
  grind

/-- The same relaxation after applying the tighter signed bound. -/
theorem improved (ht : 0 ≤ t) (hv : 0 ≤ v) (hs : t^2+v^2 ≤ 1)
    (hm : m ≤ 19/10) (hr : r ≤ 6422/10000) (hn : n ≤ 125/100)
    (hp : p = 4/100)
    (hx : x ≤ 1054/1000*t*(1/100*t+m*(110/1000*v+246/1000*p)+r)+22/10000*n)
    (hz : z = 1/4) (hy : y ≤ (125/100)^2) :
    (1-z)^2+2*z*(1-z)*x+z^2*y < (97/100)^2 := by
  have h := tilt ht hv hs hm hr hn hp hx
  rw [hz]
  grind

end Hank.Pool

#print axioms Hank.Pool.diagonal
#print axioms Hank.Pool.rankPoint
#print axioms Hank.Pool.shiftPoint
#print axioms Hank.Pool.rankSum
#print axioms Hank.Pool.rankCost
#print axioms Hank.Pool.oblique
#print axioms Hank.Pool.shiftCost
#print axioms Hank.Pool.shifted
#print axioms Hank.Pool.inverse
#print axioms Hank.Pool.tradeoff
#print axioms Hank.Pool.energy
#print axioms Hank.Pool.energySum
#print axioms Hank.Pool.recip
#print axioms Hank.Pool.secant
#print axioms Hank.Pool.root
#print axioms Hank.Pool.outside
#print axioms Hank.Pool.damping
#print axioms Hank.Pool.tilt
#print axioms Hank.Pool.improved

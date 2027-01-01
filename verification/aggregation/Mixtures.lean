import Std

set_option autoImplicit false

namespace Hank.Mixtures
open Lean.Grind Std

variable {R V : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- e is trial distance, x and c are differences of central terminal
    wealth and consumption on the second population. h is the frozen
    discrepancy and d is the public discrepancy. All norms are unscaled
    except for the coordinate weights in the paper. -/
def Estimates (d h : R) : Prop :=
  0 ≤ d ∧ 0 ≤ h ∧ ∃ e x c : R,
    e ≤ 369/100*h + 97/100*e ∧
    d ≤ 2165/1000*h + 543/1000*e ∧
    x ≤ 1054/1000 * (1845/1000*c + (55/100+3501/1000)*d) ∧
    c ≤ 272/1000*x + 246/1000*d ∧
    h ≤ 231/100*d + c

theorem transfer {d h : R} (hd : Estimates d h) :
    d ≤ 69*h ∧ h ≤ 6*d := by
  obtain ⟨hn, hp, e, x, c, he, hd, hx, hc, ha⟩ := hd
  have : e ≤ 123*h := by grind
  have : c ≤ 3*d := by grind
  grind

/-- Along a mixture segment the response at prices indexed by p is
    affine in the population argument. The gap is a vector in the
    product of the three process spaces. -/
structure Frozen (R V : Type) [Field R] [LE R] where
  read : R → R → V
  sub : V → V → V
  scale : R → V → V
  norm : V → R
  positive : ∀ v, 0 ≤ norm v
  symm : ∀ v w, norm (sub v w) = norm (sub w v)
  homogeneous : ∀ a v, 0 ≤ a → norm (scale a v) = a * norm v
  affine : ∀ p a b, 0 ≤ p → p ≤ 1 → 0 ≤ a → a ≤ b → b ≤ 1 →
    sub (read p b) (read p a) = scale (b-a) (sub (read p 1) (read p 0))

variable (F : Frozen R V) (D : R → R → R)

def residual (p b : R) := F.norm (F.sub (F.read p b) (F.read p p))
def width (p : R) := F.norm (F.sub (F.read p 1) (F.read p 0))

theorem right {p b : R} (hp : 0 ≤ p) (h : p ≤ b) (hb : b ≤ 1) :
    residual F p b = (b-p)*width F p := by
  unfold residual width
  rw [F.affine p p b hp (by grind) hp h hb, F.homogeneous _ _ (by grind)]

theorem left {p b : R} (hb : 0 ≤ b) (h : b ≤ p) (hp : p ≤ 1) :
    residual F p b = (p-b)*width F p := by
  unfold residual width
  rw [F.symm, F.affine p b p (by grind) hp hb h hp, F.homogeneous _ _ (by grind)]

/-- The triangle inequality is used only for the three equilibrium
    paths at 0,p,1. No metric or symmetry is required of the residual. -/
theorem bounds
    (est : ∀ p b, 0 ≤ p → p ≤ 1 → 0 ≤ b → b ≤ 1 →
      Estimates (D p b) (residual F p b))
    (symm : ∀ a b, D a b = D b a)
    (tri : ∀ p, 0 ≤ p → p ≤ 1 → D 0 1 ≤ D 0 p + D p 1)
    {p : R} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    D 0 1 ≤ 69*width F p ∧ width F p ≤ (6*414)*D 0 1 := by
  have h0 := transfer (est p 0 hp hp' (by grind) (by grind))
  have h1 := transfer (est p 1 hp hp' (by grind) (by grind))
  rw [left F (by grind) hp hp', symm p 0] at h0
  rw [right F hp hp' (by grind)] at h1
  have a := transfer (est 0 p (by grind) (by grind) hp hp')
  have b := transfer (est 1 p (by grind) (by grind) hp hp')
  rw [right F (by grind) hp hp'] at a
  rw [left F hp hp' (by grind), symm 1 p] at b
  have c := (transfer (est 0 1 (by grind) (by grind) (by grind) (by grind))).2
  have d := (transfer (est 1 0 (by grind) (by grind) (by grind) (by grind))).2
  rw [left F (by grind) (by grind) (by grind), symm 1 0] at d
  rw [right F (by grind) (by grind) (by grind)] at c
  have h₀ : width F 0 ≤ 6*D 0 1 := by grind
  have h₁ : width F 1 ≤ 6*D 0 1 := by grind
  have u := OrderedRing.mul_le_mul_of_nonneg_left h₀ hp
  have v := OrderedRing.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-p by grind)
  have w := tri p hp hp'
  grind

theorem segment
    (est : ∀ p b, 0 ≤ p → p ≤ 1 → 0 ≤ b → b ≤ 1 →
      Estimates (D p b) (residual F p b))
    (symm : ∀ a b, D a b = D b a)
    (tri : ∀ p, 0 ≤ p → p ≤ 1 → D 0 1 ≤ D 0 p + D p 1)
    {p b : R} (hp : 0 ≤ p) (h : p ≤ b) (hb : b ≤ 1) :
    (b-p)*D 0 1 ≤ 414*D p b ∧ D p b ≤ 414^2*(b-p)*D 0 1 := by
  have hp' : p ≤ 1 := by grind
  have v := bounds F D est symm tri hp hp'
  have lo := OrderedRing.mul_le_mul_of_nonneg_left v.1 (show 0 ≤ b-p by grind)
  have hi := OrderedRing.mul_le_mul_of_nonneg_left v.2 (show 0 ≤ b-p by grind)
  have mid := transfer (est p b hp hp' (by grind) hb)
  rw [right F hp h hb] at mid
  grind

end Hank.Mixtures

#print axioms Hank.Mixtures.transfer
#print axioms Hank.Mixtures.right
#print axioms Hank.Mixtures.left
#print axioms Hank.Mixtures.bounds
#print axioms Hank.Mixtures.segment

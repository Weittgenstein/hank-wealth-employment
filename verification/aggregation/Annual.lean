import Std

set_option autoImplicit false

namespace Hank.Annual
open Lean.Grind Std

variable {S R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Distance on the constrained space, so invariance is a typing
    obligation for the application. Completeness is sequential. -/
structure Space (S R : Type) [Field R] [LE R] [LT R] where
  d : S → S → R
  nonneg : ∀ x y, 0 ≤ d x y
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  complete : ∀ u : Nat → S,
    (∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, ∀ m ≥ N, d (u n) (u m) < e) →
    ∃ x, ∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, d x (u n) < e

def step (f : S → S) (x : S) : Nat → S
  | 0 => x
  | n + 1 => f (step f x n)

def copies (a : R) : Nat → R
  | 0 => 0
  | n + 1 => copies a n + a

variable (X : Space S R) (f : S → S)

theorem shift (x : S) (n k : Nat) :
    step f x (n+k) = step f (step f x k) n := by
  induction n with
  | zero => simp [step]
  | succ n ih => simp only [Nat.succ_add, step, ih]

theorem positive (e : R) (he : 0 < e) (n : Nat) : 0 ≤ copies e n := by
  induction n with
  | zero => simp [copies]
  | succ k hk => rw [copies]; grind

theorem radius (lip : ∀ x y, X.d (f x) (f y) ≤ 9/10 * X.d x y)
    (x : S) (n : Nat) : X.d x (step f x n) ≤ 10 * X.d x (f x) := by
  induction n with
  | zero =>
    rw [step, (X.zero x x).mpr rfl]
    have := X.nonneg x (f x)
    grind
  | succ n ih =>
    rw [step]
    have := X.tri x (f x) (f (step f x n))
    have := lip x (step f x n)
    grind

/-- The same waiting time works for every pair at a bounded distance.
    Only the Archimedean property will be needed to choose this time. -/
theorem delay (lip : ∀ x y, X.d (f x) (f y) ≤ 9/10 * X.d x y)
    (x y : S) (e : R) (he : 0 < e) (n : Nat)
    (far : e ≤ X.d (step f x n) (step f y n)) :
    e + copies (e/10) n ≤ X.d x y := by
  induction n generalizing x y with
  | zero =>
    rw [copies]
    change e ≤ X.d x y at far
    grind
  | succ n ih =>
    rw [shift f x n 1, shift f y n 1] at far
    have h := ih (f x) (f y) far
    have hl := lip x y
    have hn := positive (e/10) (by grind) n
    rw [copies]
    grind

theorem fixed (arch : ∀ a : R, 0 < a → ∀ b, ∃ n, b < copies a n)
    (lip : ∀ x y, X.d (f x) (f y) ≤ 9/10 * X.d x y) (x : S) :
    ∃ z, f z = z ∧ (∀ y, f y = y → y = z) ∧
      (∀ y, X.d y z ≤ 10 * X.d y (f y)) ∧
      ∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, X.d z (step f x n) < e := by
  have c : ∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      X.d (step f x n) (step f x m) < e := by
    intro e he
    obtain ⟨N,hN⟩ := arch (e/10) (by grind) (20 * X.d x (f x))
    refine ⟨N, ?_⟩
    intro n hn m hm
    have h (i j : Nat) : X.d (step f x (N+i)) (step f x (N+j)) < e := by
      rw [shift f x N i, shift f x N j]
      apply Classical.byContradiction
      intro bad
      have h₁ := delay X f lip (step f x i) (step f x j) e he N (by grind)
      have h₂ := X.tri (step f x i) x (step f x j)
      have h₃ := X.symm (step f x i) x
      have h₄ := radius X f lip x i
      have h₅ := radius X f lip x j
      grind
    simpa [Nat.add_sub_of_le hn, Nat.add_sub_of_le hm] using h (n-N) (m-N)
  obtain ⟨z,hz⟩ := X.complete (step f x) c
  have fz : f z = z := by
    apply (X.zero _ _).mp
    have hn := X.nonneg (f z) z
    apply Classical.byContradiction
    intro bad
    obtain ⟨N,hN⟩ := hz (X.d (f z) z / 2) (by grind)
    have h₁ := hN N (by omega)
    have h₂ := hN (N+1) (by omega)
    rw [step] at h₂
    have h₃ := X.tri (f z) (f (step f x N)) z
    have h₄ := X.symm (f (step f x N)) z
    have h₅ := lip z (step f x N)
    grind
  have bound (y : S) : X.d y z ≤ 10 * X.d y (f y) := by
    have h := X.tri y (f y) z
    have l := lip y z
    rw [fz] at l
    grind
  refine ⟨z,fz,?_,bound,hz⟩
  intro y hy
  apply (X.zero _ _).mp
  have h := bound y
  rw [hy, (X.zero y y).mpr rfl] at h
  have := X.nonneg y z
  grind

/-- B is terminal household error, P is public spread error, W is
    pointwise terminal error (zero for the L² version). V is the
    intermediate consumption error. The conclusion includes existence,
    uniqueness, a residual bound and convergence from the given start. -/
theorem annual (arch : ∀ a : R, 0 < a → ∀ b, ∃ n, b < copies a n)
    (B P W V : S → S → R)
    (metric : ∀ x y, B x y ≤ X.d x y ∧ 20 * P x y ≤ X.d x y ∧
      W x y ≤ 20 * X.d x y ∧
      (X.d x y = B x y ∨ X.d x y = 20 * P x y ∨ 20 * X.d x y = W x y))
    (cons : ∀ x y, V x y ≤ 289/1000 * B x y + 49/100 * P x y)
    (budget : ∀ x y, B (f x) (f y) ≤ 1054/1000 * (2535/1000 * V x y + 892/1000 * P x y))
    (price : ∀ x y, P (f x) (f y) ≤ 61/1000 * V x y + 12/1000 * P x y)
    (tags : ∀ x y, W (f x) (f y) ≤ 58/100 * W x y + 4 * X.d x y)
    (x : S) :
    ∃ z, f z = z ∧ (∀ y, f y = y → y = z) ∧
      (∀ y, X.d y z ≤ 10 * X.d y (f y)) ∧
      ∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, X.d z (step f x n) < e := by
  apply fixed X f arch _ x
  intro a b
  have := X.nonneg a b
  have h := metric a b
  have k := metric (f a) (f b)
  have u := cons a b
  have v := budget a b
  have w := price a b
  have t := tags a b
  grind


/-- At a fixed outside label, d is the full input distance, z the L²
    output difference divided by 12, q the nonnegative energy norm.
    The two alternatives keep the scale-specific constants paired. -/
def Energy (d z q : R) : Prop :=
  (1452/100*z ≤ q ∧ q^2 ≤ 1303/100*d*q + 72/100*d^2) ∨
  (1296/100*z ≤ q ∧ q^2 ≤ 811/100*d*q + 65/100*d^2)


/-- Direct Cauchy bounds from the spending comparison.
    i is the income bound scaled to the actual input distance. -/
def Estimate (d z q i : R) : Prop :=
  0 ≤ q ∧
  ((121/100*(12*z) ≤ q ∧ i ≤ 27022284/10000000*d ∧
      q^2 ≤ (444/100*i + (747/100*76/100+20)*(4/100*d))*q +
        655/100*(4/100*d)*(i+76/100*(4/100*d))) ∨
   (108/100*(12*z) ≤ q ∧ i ≤ 24382243/10000000*d ∧
      q^2 ≤ (290/100*i + (747/100*76/100+20)*(4/100*d))*q +
        655/100*(4/100*d)*(i+76/100*(4/100*d))))

theorem coefficients {d z q i : R} (hd : 0 ≤ d)
    (h : Estimate d z q i) : Energy d z q := by
  have h₀ : 0 ≤ d^2 := OrderedRing.sq_nonneg
  have h₁ := OrderedRing.mul_nonneg hd h.1
  rcases h with ⟨hq, ⟨hz,hi,he⟩ | ⟨hz,hi,he⟩⟩
  · have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hi hd
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hi hq
    left
    grind
  · have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hi hd
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hi hq
    right
    grind

theorem outside {d z q : R} (hd : 0 ≤ d) (h : Energy d z q) :
    z ≤ 91/100*d := by
  apply Classical.byContradiction
  intro bad
  rcases h with ⟨hz, he⟩ | ⟨hz, he⟩
  · have h₁ := OrderedRing.mul_pos (show 0 < q-132/10*d by grind)
        (show 0 < q-1303/100*d by grind)
    have h₂ := OrderedRing.mul_nonneg hd (show 0 ≤ q-132/10*d by grind)
    have h₃ : 0 ≤ d^2 := OrderedRing.sq_nonneg
    grind
  · have h₁ := OrderedRing.mul_pos (show 0 < q-11*d by grind)
        (show 0 < q-811/100*d by grind)
    have h₂ := OrderedRing.mul_nonneg hd (show 0 ≤ q-11*d by grind)
    have h₃ : 0 ≤ d^2 := OrderedRing.sq_nonneg
    grind

/-- Near-supremum witnesses allow a diffuse population. In the empty
    case take z = q = i = 0 for every tolerance. -/
theorem population {d Z : R} (hd : 0 ≤ d)
    (witness : ∀ ε : R, 0 < ε → ∃ z q i, Z ≤ z + ε ∧ Estimate d z q i) :
    Z ≤ 91/100*d := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,q,i,hw,he⟩ := witness ((Z-91/100*d)/2) (by grind)
  have := outside hd (coefficients hd he)
  grind

/-- Squared distance after projection, with the raw inner product
    and the raw squared distance bounded before relaxation. -/
theorem damp {d b c r : R} (hd : 0 ≤ d)
    (hp : b^2 ≤ 9/16*d^2 + 3/8*c + 1/16*r)
    (hc : c ≤ 745/1000*d^2) (hr : r ≤ 25/16*d^2) :
    b ≤ 97/100*d := by
  apply Classical.byContradiction
  intro bad
  have h₁ := OrderedRing.mul_pos (show 0 < b-97/100*d by grind)
      (show 0 < b+97/100*d by grind)
  have h₂ : 0 ≤ d^2 := OrderedRing.sq_nonneg
  grind

/-- Four steps give a contraction below 9/10. The unique fixed point
    of that iterate is fixed by the original map, which commutes with it. -/
theorem relaxed (arch : ∀ a : R, 0 < a → ∀ b, ∃ n, b < copies a n)
    (lip : ∀ x y, X.d (f x) (f y) ≤ 97/100 * X.d x y) (x : S) :
    ∃ z, f z = z ∧ (∀ y, f y = y → y = z) ∧
      (∀ y, 3 * X.d y z ≤ 100 * X.d y (f y)) ∧
      ∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, X.d z (step f x n) < e := by
  let g := fun y => f (f (f (f y)))
  have glip (a b : S) : X.d (g a) (g b) ≤ 9/10 * X.d a b := by
    have h₀ := X.nonneg a b
    have h₁ := lip a b
    have h₂ := lip (f a) (f b)
    have h₃ := lip (f (f a)) (f (f b))
    have h₄ := lip (f (f (f a))) (f (f (f b)))
    unfold g
    grind
  obtain ⟨z,hz,unique,_,conv⟩ := fixed X g arch glip x
  have fz : f z = z := unique (f z) (congrArg f hz)
  have bound (y : S) : 3 * X.d y z ≤ 100 * X.d y (f y) := by
    have h := X.tri y (f y) z
    have l := lip y z
    rw [fz] at l
    grind
  refine ⟨z,fz,?_,bound,?_⟩
  · intro y fy
    exact unique y (by simp [g,fy])
  · have four (k : Nat) : step f x (4*k) = step g x k := by
      induction k with
      | zero => rfl
      | succ n ih => rw [Nat.mul_succ]; simp only [step, ih, g]
    intro e he
    obtain ⟨N,hN⟩ := conv e he
    refine ⟨4*N, ?_⟩
    intro n hn
    have later (k : Nat) : X.d z (step f x (4*N+k)) < e := by
      induction k with
      | zero => rw [Nat.add_zero, four]; exact hN N (by omega)
      | succ k ih =>
        rw [Nat.add_succ, step]
        have h := lip z (step f x (4*N+k))
        rw [fz] at h
        grind
    simpa [Nat.add_sub_of_le hn] using later (n-4*N)

/-- B0 on a complete invariant input space. B, P, Z are the distances
    in the three coordinates after scaling (including the essential
    supremum on the third). No individual label need attain it. -/
theorem extended (arch : ∀ a : R, 0 < a → ∀ b, ∃ n, b < copies a n)
    (B P Z : S → S → R)
    (metric : ∀ x y, X.d x y = B x y ∨ X.d x y = P x y ∨ X.d x y = Z x y)
    (raw : ∀ x y, ∃ c r : R,
      B (f x) (f y)^2 ≤ 9/16*(X.d x y)^2 + 3/8*c + 1/16*r ∧
      c ≤ 745/1000*(X.d x y)^2 ∧ r ≤ 25/16*(X.d x y)^2)
    (price : ∀ x y, P (f x) (f y) ≤ 7/10 * X.d x y)
    (labels : ∀ x y, ∀ ε : R, 0 < ε → ∃ z q i,
      Z (f x) (f y) ≤ z + ε ∧ Estimate (X.d x y) z q i)
    (x : S) :
    ∃ z, f z = z ∧ (∀ y, f y = y → y = z) ∧
      (∀ y, 3 * X.d y z ≤ 100 * X.d y (f y)) ∧
      ∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, X.d z (step f x n) < e := by
  apply relaxed X f arch _ x
  intro a b
  have hd := X.nonneg a b
  rcases metric (f a) (f b) with h | h | h
  · obtain ⟨c,r,hp,hc,hr⟩ := raw a b
    rw [h]
    exact damp hd hp hc hr
  · have := price a b
    grind
  · have := population hd (labels a b)
    grind

end Hank.Annual

#print axioms Hank.Annual.shift
#print axioms Hank.Annual.positive
#print axioms Hank.Annual.radius
#print axioms Hank.Annual.delay
#print axioms Hank.Annual.fixed
#print axioms Hank.Annual.annual

#print axioms Hank.Annual.coefficients
#print axioms Hank.Annual.outside
#print axioms Hank.Annual.population
#print axioms Hank.Annual.damp
#print axioms Hank.Annual.relaxed
#print axioms Hank.Annual.extended

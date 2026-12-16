import PPT.Analytic.DefectLimits
import PPT.Analytic.DefectJensen

/-!
# Pointwise paired inverse determinant moment comparison

For each positive spectral defect, the associated exponent can be
enlarged to the whole defect budget after pairing the two opposite
angular signs. This theorem uses finite Jensen, not fractional powers.
The only real-analysis hypotheses here are the standard exponential
identities/convexity and the log series on (-1,1).
-/

namespace PPT.Analytic.DefectConcentration
open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I : Type v}

structure ExpLog (R : Type u) [Field R] [LE R] [LT R] where
  exp : R → R
  log : R → R
  zero : exp 0 = 1
  add : ∀ a b, exp (a+b) = exp a*exp b
  exp_log : ∀ a, 0 < a → exp (log a) = a
  exp_mono : ∀ a b, a ≤ b → exp a ≤ exp b
  convex : Convex exp

namespace ExpLog
variable (F : ExpLog R)

theorem neg_log {a : R} (ha : 0 < a) : F.exp (-F.log a) = a⁻¹ := by
  have he := F.add (-F.log a) (F.log a)
  rw [show -F.log a+F.log a = 0 by grind,F.zero,F.exp_log _ ha] at he
  have hc := Field.mul_inv_cancel (show a ≠ 0 by grind)
  have := congrArg (fun x => a⁻¹*x) he
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem natural_scale (x : R) (k : Nat) : F.exp ((k:R)*x) = (F.exp x)^k := by
  induction k with
  | zero => rw [Semiring.natCast_zero,Semiring.zero_mul,F.zero,Semiring.pow_zero]
  | succ k ih =>
    rw [Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul,F.add,ih,Semiring.pow_succ]

def product (s : List I) (f : I → R) : R := s.foldr (fun i z => f i*z) 1

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem product_local (s : List I) (f g : I → R) (h : ∀ i ∈ s, f i = g i) :
    product s f = product s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change f i*product s f = g i*product s g
    rw [h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_local (s : List I) (f g : I → R) (h : ∀ i ∈ s, f i = g i) :
    total s f = total s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [total_cons,total_cons,h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_exp (s : List I) (f : I → R) :
    F.exp (total s f) = product s (fun i => F.exp (f i)) := by
  induction s with
  | nil => exact F.zero
  | cons i s ih =>
    change F.exp (f i+total s f) = F.exp (f i)*product s (fun j => F.exp (f j))
    rw [F.add,ih]

/-- At the two paired angles the rational denominators have opposite
linear terms and the exponential numerators have the corresponding
compensating signs. -/
def factor (p w t : R) (e : Bool) :=
  if e then F.exp (-(t*w))/(1-plusArg p w t)
  else F.exp (t*w)/(1-minusArg p w t)

def y (p w t : R) (e : Bool) := if e then odd F.log p w t else -(odd F.log p w t)

theorem angle_factor {p w t : R} (e : Bool) (ht : 0 < t)
    (hu : plusArg p w t < 1) (hv : minusArg p w t < 1) :
    F.exp (t^2*(p+even F.log p w t+F.y p w t e)) = F.factor p w t e ∧
    F.exp (t^2*(p+even F.log p w t-F.y p w t e)) = F.factor p w t (!e) := by
  obtain ⟨hl,hr⟩ := normalized_pair F.log ht (p:=p) (w:=w)
  have h₁ : F.exp (t^2*(p+even F.log p w t+odd F.log p w t)) = F.factor p w t true := by
    rw [hl,show -t*w-F.log (1-plusArg p w t)=
      -(t*w)+(-F.log (1-plusArg p w t)) by grind,F.add]
    simp only [factor,↓reduceIte,F.neg_log (show 0<1-plusArg p w t by grind),Field.div_eq_mul_inv]
  have h₂ : F.exp (t^2*(p+even F.log p w t-odd F.log p w t)) = F.factor p w t false := by
    rw [hr,show t*w-F.log (1-minusArg p w t)=
      t*w+(-F.log (1-minusArg p w t)) by grind,F.add]
    simp only [factor,Bool.false_eq_true,ite_false,F.neg_log (show 0<1-minusArg p w t by grind),
      Field.div_eq_mul_inv]
  cases e
  · have h₃ : p+even F.log p w t+-odd F.log p w t =
       p+even F.log p w t-odd F.log p w t := by grind
    have h₄ : p+even F.log p w t-(-odd F.log p w t) =
       p+even F.log p w t+odd F.log p w t := by grind
    simpa only [y,Bool.false_eq_true,ite_false,Bool.not_false,h₃,h₄] using And.intro h₂ h₁
  · simp only [y,↓reduceIte,Bool.not_true]
    exact ⟨h₁,h₂⟩

theorem angle_factor_pow {p w t : R} (e : Bool) (k : Nat) (ht : 0 < t)
    (hu : plusArg p w t < 1) (hv : minusArg p w t < 1) :
    F.exp ((k:R)*t^2*(p+even F.log p w t+F.y p w t e)) = (F.factor p w t e)^k ∧
    F.exp ((k:R)*t^2*(p+even F.log p w t-F.y p w t e)) = (F.factor p w t (!e))^k := by
  obtain ⟨hl,hr⟩ := F.angle_factor e ht hu hv
  rw [Semiring.mul_assoc,Semiring.mul_assoc,F.natural_scale,F.natural_scale,hl,hr]
  exact ⟨rfl,rfl⟩

/-- The factor on the concentrated side follows from normalized log
profiles and finite Jensen. Zero-defect factors are unit factors and
are omitted from the indexing list. -/
theorem moment_product (L : OrderedLimit R) (hlog : LogSeries L F.log)
    (s : List I) (p w t : I → R) (e : I → Bool) (k : Nat) {T : R}
    (hT : 0 < T) (h₁ : ∀ i ∈ s, 0 ≤ p i ∧ 0 ≤ w i ∧ 0 < t i ∧ t i ≤ T)
    (h₂ : total s (fun i => (t i)^2) = T^2)
    (h₃ : ∀ i ∈ s, plusArg (p i) (w i) T < 1) :
    product s (fun i => (F.factor (p i) (w i) (t i) (e i))^k) +
      product s (fun i => (F.factor (p i) (w i) (t i) (!(e i)))^k) ≤
      total s (fun i => (t i)^2/T^2*
        ((F.factor (p i) (w i) T true)^k+(F.factor (p i) (w i) T false)^k)) := by
  let W := fun i => (t i)^2/T^2
  let a := (k:R)*T^2
  let x := fun i => a*(p i+even F.log (p i) (w i) (t i))
  let y := fun i => a*F.y (p i) (w i) (t i) (e i)
  let X := fun i => a*(p i+even F.log (p i) (w i) T)
  let Y := fun i => a*odd F.log (p i) (w i) T
  have hd : T^2 ≠ 0 := by
    have := mul_pos hT hT
    grind
  have hi := Field.mul_inv_cancel hd
  have ha : 0 ≤ a := mul_nonneg (natCast_nonneg (R:=R) (a:=k)) sq_nonneg
  have hW (i : I) : 0 ≤ W i := by
    have hp : 0 < T^2 := by have := mul_pos hT hT; grind
    have hinv : 0 ≤ (T^2)⁻¹ := by apply cancel_pos hp; grind
    unfold W
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg sq_nonneg hinv
  have hWs : total s W = 1 := by
    unfold W
    simp only [Field.div_eq_mul_inv,total_scale_right,h₂,hi]
  have at_i (i : I) (hi : i ∈ s) :=
    argument_interval (h₁ i hi).1 (h₁ i hi).2.1 (show 0 ≤ t i by have := (h₁ i hi).2.2.1; grind)
      (h₁ i hi).2.2.2 (h₃ i hi)
  have at_T (i : I) (hi : i ∈ s) :=
    argument_interval (h₁ i hi).1 (h₁ i hi).2.1 (show 0 ≤ T by grind) (le_refl T) (h₃ i hi)
  have hXY (i : I) (hi : i ∈ s) : x i ≤ X i ∧ -(Y i) ≤ y i ∧ y i ≤ Y i := by
    obtain ⟨hp,hw,ht,hsmall⟩ := h₁ i hi
    obtain ⟨hup,huq,hvp,hvq⟩ := at_i i hi
    obtain ⟨hUp,hUq,hVp,hVq⟩ := at_T i hi
    obtain ⟨he,ho⟩ := even_odd_mono L F.log hlog hp hw ht hsmall hup huq hvp hvq hUp hUq hVp hVq
    have h0 := odd_nn L F.log hlog hp hw ht hup huq hvp hvq
    have hx : x i ≤ X i := mul_le_mul_of_nonneg_left (show p i+even F.log (p i) (w i) (t i) ≤
      p i+even F.log (p i) (w i) T by grind) ha
    refine ⟨hx,?_⟩
    have hy := mul_le_mul_of_nonneg_left ho ha
    have hy0 := mul_nonneg ha h0
    cases hh : e i <;> simp only [Y,y,ExpLog.y,hh,↓reduceIte] <;> grind
  have hbound := paired_concentration F.exp F.convex F.exp_mono s W x y X Y
    (fun i _ => hW i) hWs (fun i hi => (hXY i hi).1) (fun i hi => (hXY i hi).2)
  have hscale (i : I) (z : R) : W i*(a*z) = (k:R)*(t i)^2*z := by
    unfold W a
    rw [Field.div_eq_mul_inv]
    have := congrArg (fun z₀ => (k:R)*(t i)^2*z*z₀) hi
    grind
  have hex₁ :
      F.exp (total s (fun i => W i*x i)+total s (fun i => W i*y i)) =
        product s (fun i => (F.factor (p i) (w i) (t i) (e i))^k) := by
    rw [← total_add,F.total_exp]
    apply product_local
    intro i hi
    have h := (F.angle_factor_pow (e i) k (h₁ i hi).2.2.1 (at_i i hi).2.1 (at_i i hi).2.2.2).1
    unfold x y
    rw [hscale,hscale,← Semiring.left_distrib]
    exact h
  have hex₂ :
      F.exp (total s (fun i => W i*x i)-total s (fun i => W i*y i)) =
        product s (fun i => (F.factor (p i) (w i) (t i) (!(e i)))^k) := by
    rw [← total_sub,F.total_exp]
    apply product_local
    intro i hi
    have h := (F.angle_factor_pow (e i) k (h₁ i hi).2.2.1 (at_i i hi).2.1 (at_i i hi).2.2.2).2
    unfold x y
    rw [hscale,hscale]
    have eq : (k:R)*(t i)^2*(p i+even F.log (p i) (w i) (t i))-
        (k:R)*(t i)^2*F.y (p i) (w i) (t i) (e i) =
      (k:R)*(t i)^2*(p i+even F.log (p i) (w i) (t i)-F.y (p i) (w i) (t i) (e i)) := by grind
    rwa [eq]
  have hrhs : total s (fun i => W i*paired F.exp (X i) (Y i)) =
      total s (fun i => W i*((F.factor (p i) (w i) T true)^k+(F.factor (p i) (w i) T false)^k)) := by
    apply total_local
    intro i hi
    obtain ⟨hl,hr⟩ := F.angle_factor_pow true k hT (at_T i hi).2.1 (at_T i hi).2.2.2
    simp only [ExpLog.y,↓reduceIte,Bool.not_true] at hl hr
    unfold paired X Y a
    have eq₁ : (k:R)*T^2*(p i+even F.log (p i) (w i) T)+(k:R)*T^2*odd F.log (p i) (w i) T =
        (k:R)*T^2*(p i+even F.log (p i) (w i) T+odd F.log (p i) (w i) T) := by grind
    have eq₂ : (k:R)*T^2*(p i+even F.log (p i) (w i) T)-(k:R)*T^2*odd F.log (p i) (w i) T =
        (k:R)*T^2*(p i+even F.log (p i) (w i) T-odd F.log (p i) (w i) T) := by grind
    rw [eq₁,eq₂,hl,hr]
  rw [hrhs] at hbound
  unfold paired at hbound
  rwa [hex₁,hex₂] at hbound

theorem exp_neg (a : R) : F.exp (-a) = (F.exp a)⁻¹ := by
  have he := F.add (-a) a
  rw [show -a+a=0 by grind,F.zero] at he
  have hn : F.exp a ≠ 0 := by
    intro hz
    rw [hz,Semiring.mul_zero] at he
    exact Field.zero_ne_one he.symm
  have hs := Field.mul_inv_cancel hn
  have := congrArg (fun z => z*(F.exp a)⁻¹) he
  grind

/-- Drop the numerator at the concentrated radius, using only
the usual elementary exponential upper bound e^h(1-h)≤1. -/
theorem plain_after_pair (hgeom : ∀ h : R, 0 ≤ h → h < 1 → F.exp h*(1-h) ≤ 1)
    {p w T : R} (hp : 0 ≤ p) (hw : 0 ≤ w) (hT : 0 ≤ T)
    (hu : plusArg p w T < 1) (k : Nat) (hk : k=1 ∨ k=2) :
    (F.factor p w T true)^k+(F.factor p w T false)^k ≤
      (1/(1-plusArg p w T))^k+(1/(1-minusArg p w T))^k := by
  let a := 1-p*T^2
  let h := T*w
  let b := F.exp h
  have ha : a ≤ 1 := by
    dsimp only [a]
    have := mul_nonneg hp (sq_nonneg (a:=T))
    grind
  have h0 : 0 ≤ h := mul_nonneg hT hw
  have h1 : h < a := by
    dsimp [a,h,plusArg] at hu ⊢
    grind
  have hb : 1 ≤ b := by
    unfold b
    rw [← F.zero] at *
    exact F.exp_mono _ _ h0
  have hh := hgeom h h0 (by grind)
  have he : F.factor p w T true = 1/(b*(a-h)) := by
    unfold factor
    simp only [↓reduceIte,F.exp_neg,Field.div_eq_mul_inv,Field.inv_mul,Semiring.one_mul]
    have eq : 1-plusArg p w T = a-h := by unfold plusArg a h; grind
    rw [eq]
  have ho : F.factor p w T false = b/(a+h) := by
    unfold factor
    simp only [Bool.false_eq_true,ite_false]
    have eq : 1-minusArg p w T = a+h := by unfold minusArg a h; grind
    rw [eq]
  have ep : 1-plusArg p w T = a-h := by unfold plusArg a h; grind
  have eo : 1-minusArg p w T = a+h := by unfold minusArg a h; grind
  rw [he,ho,ep,eo]
  obtain ⟨hl,hr⟩ := drop_numerator_two h0 h1 ha hb (show b*(1-h)≤1 from hh)
  rcases hk with rfl | rfl
  · simpa only [Semiring.pow_one] using hl
  · have hs (c d : R) : (c/d)^2=c^2/d^2 := by
      rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv,Semiring.pow_succ,Semiring.pow_one,
        Semiring.pow_succ,Semiring.pow_one,Semiring.pow_succ,Semiring.pow_one,Field.inv_mul]
      grind
    have hu₂ : (b*(a-h))^2 = b^2*(a-h)^2 := by grind
    simpa only [hs,Semiring.one_pow,hu₂] using hr

end ExpLog
end
end PPT.Analytic.DefectConcentration


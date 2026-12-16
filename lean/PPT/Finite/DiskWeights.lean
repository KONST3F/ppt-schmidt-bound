import PPT.Finite.DiskParity

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Weighted displacement when the dimension is odd

The proof never divides by β. It first derives the single-direction
quadratic constraint, then applies the weighted triangle inequality.
The resulting improvement is only for the average of squared offsets,
not the common radius used in the coefficient bounds.
-/

namespace Geometry
open PPT.Analytic

variable {x t t' c e D δ m Δ : R}

theorem quadratic_center {A : R} (ha : 0 < A)
    (h : ∀ u v, 2*direction u v c e ≤ Δ + A*sqNorm u v) :
    sqNorm c e ≤ Δ*A := by
  have hn : A ≠ 0 := by grind
  have hh := mul_le_mul_of_nonneg_right (h (c/A) (-(e/A))) (show 0 ≤ A by grind)
  have hc := Field.div_mul_cancel (x := c) hn
  have he := Field.div_mul_cancel (x := e) hn
  unfold sqNorm direction at *
  generalize c/A = p at hh hc
  generalize e/A = q at hh he
  rw [← hc,← he] at hh ⊢
  grind

/-- Elimination of the real and imaginary parts of ζ from the upper
and lower defect estimates, before summing over the mixed letters. -/
theorem odd_center (hd : 6 ≤ D) (hm : x^2 ≤ m*m)
    (h : ∀ u v, 1+sqNorm u v-(x+direction u v t t')^2 ≤
      δ+2*D*sqNorm u v-2*direction u v c e) :
    sqNorm (c-x*t) (e-x*t') ≤ (m*m-(1-δ))*(2*D-1+sqNorm t t') := by
  apply quadratic_center (by have := sqNorm_nn t t'; grind)
  intro u v
  have := h u v
  have := cauchy (u := u) (v := v) (c := t) (e := t')
  unfold direction at *
  grind

theorem psd_pair {A B G : R} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ p q : R, 0 ≤ p^2*A+2*p*q*G+q^2*B) :
    G^2 ≤ A*B := by
  by_cases hp : 0 < A
  · have := h (-G) A
    rw [← mul_le_mul_iff_of_pos_left hp]
    grind
  by_cases hq : 0 < B
  · have := h B (-G)
    rw [← mul_le_mul_iff_of_pos_left hq]
    grind
  have hA : A = 0 := by grind
  have hB : B = 0 := by grind
  have hh := h (-G) 1
  rw [hA,hB] at hh ⊢
  grind

variable {I : Type w} {L : List I} {w c₁ c₂ t₁ t₂ : I → R}

def wNorm (L : List I) (w u v : I → R) :=
  total L (fun i => w i*sqNorm (u i) (v i))
def wPair (L : List I) (w u v y z : I → R) :=
  total L (fun i => w i*(u i*y i+v i*z i))

theorem wNorm_nn (hw : ∀ i ∈ L, 0 ≤ w i) (u v : I → R) :
    0 ≤ wNorm L w u v :=
  total_nn L (fun i hi => mul_nonneg (hw i hi) (sqNorm_nn _ _))

theorem wCauchy (hw : ∀ i ∈ L, 0 ≤ w i) :
    (wPair L w c₁ c₂ t₁ t₂)^2 ≤ wNorm L w c₁ c₂*wNorm L w t₁ t₂ := by
  apply psd_pair (wNorm_nn hw _ _) (wNorm_nn hw _ _)
  intro p q
  unfold wNorm wPair
  rw [← total_scale,← total_scale,← total_scale,← total_add,← total_add]
  apply total_nn
  intro i hi
  have := mul_nonneg (hw i hi)
    (sqNorm_nn (p*c₁ i+q*t₁ i) (p*c₂ i+q*t₂ i))
  unfold sqNorm at *
  grind

theorem weighted_triangle {s r : R} (hw : ∀ i ∈ L, 0 ≤ w i)
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ha : wNorm L w (fun i => c₁ i-x*t₁ i) (fun i => c₂ i-x*t₂ i) ≤ s^2)
    (hb : x^2*wNorm L w t₁ t₂ ≤ r^2) :
    wNorm L w c₁ c₂ ≤ (r+s)^2 := by
  let a := fun i => c₁ i-x*t₁ i
  let b := fun i => c₂ i-x*t₂ i
  have hdot : x*wPair L w a b t₁ t₂ ≤ r*s := by
    apply PPT.Finite.of_sq (mul_nonneg hr hs)
    have h1 := mul_le_mul_of_nonneg_left
      (wCauchy (c₁ := a) (c₂ := b) (t₁ := t₁) (t₂ := t₂) hw)
      (sq_nonneg (a := x))
    have h2 := mul_le_mul_of_nonneg_left hb (wNorm_nn hw a b)
    have h3 := mul_le_mul_of_nonneg_right ha (sq_nonneg (a := r))
    change wNorm L w a b * r^2 ≤ s^2*r^2 at h3
    grind
  have he : wNorm L w c₁ c₂ ≤ wNorm L w a b + 2*x*wPair L w a b t₁ t₂ +
      x^2*wNorm L w t₁ t₂ := by
    unfold wNorm wPair
    rw [← total_scale,← total_scale,← total_add,← total_add]
    apply total_mono
    intro i _
    unfold a b sqNorm
    grind
  change wNorm L w a b ≤ s^2 at ha
  grind

variable [Roots R]
open Roots

theorem weighted_odd {β : R} (hd : 6 ≤ D) (hβ : β ≤ 1) (hm : 0 ≤ m)
    (hx : x^2 ≤ m*m) (hΔ : 0 ≤ Δ) (hw : ∀ i ∈ L, 0 ≤ w i)
    (hs : total L w = β) (ht : wNorm L w t₁ t₂ ≤ (1-β)*Δ)
    (hc : ∀ i ∈ L, sqNorm (c₁ i-x*t₁ i) (c₂ i-x*t₂ i) ≤ Δ*(2*D-1+sqNorm (t₁ i) (t₂ i))) :
    wNorm L w c₁ c₂ ≤ (m*root ((1-β)*Δ)+root (Δ*((2*D-1)*β+(1-β)*Δ)))^2 := by
  have hb : 0 ≤ β := by rw [← hs]; exact total_nn L hw
  have he := mul_nonneg (show 0 ≤ 1-β by grind) hΔ
  have hp := mul_nonneg (show 0 ≤ 2*D-1 by grind) hb
  have hq := mul_nonneg hΔ (show 0 ≤ (2*D-1)*β+(1-β)*Δ by grind)
  apply weighted_triangle (x := x) (t₁ := t₁) (t₂ := t₂) hw (nn _) (mul_nonneg hm (nn _))
  · rw [sq _ hq]
    have h1 : wNorm L w (fun i => c₁ i-x*t₁ i) (fun i => c₂ i-x*t₂ i) ≤
        Δ*((2*D-1)*total L w+wNorm L w t₁ t₂) := by
      unfold wNorm
      rw [← total_scale L (2*D-1),← total_add,← total_scale]
      apply total_mono
      intro i hi
      have := mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)
      grind
    rw [hs] at h1
    have := mul_le_mul_of_nonneg_left ht hΔ
    grind
  · have h1 := mul_le_mul_of_nonneg_right hx (wNorm_nn hw t₁ t₂)
    have h2 := mul_le_mul_of_nonneg_left ht (mul_nonneg hm hm)
    have h3 := congrArg (fun q => m*m*q) (sq _ he)
    grind

end Geometry

end
end PPT.Finite


import PPT.Five.FirstTransfer
import PPT.Finite.DiskAggregation

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (Roots smaller)
open PPT.Finite.Roots
open PPT.Finite.Geometry
open PPT.Analytic

noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Roots R]
variable {s : Controls R 1}

theorem odd_center5 {x t t' c e δ : R}
    (h : ∀ u v, 1+sqNorm u v-(x+direction u v t t')^2 ≤
      δ+10*sqNorm u v-2*direction u v c e) :
    sqNorm (c-x*t) (e-x*t') ≤ (x^2-(1-δ))*(9+sqNorm t t') := by
  apply quadratic_center (by have := sqNorm_nn t t'; grind)
  intro u v
  have := h u v
  have := cauchy (u := u) (v := v) (c := t) (e := t')
  unfold direction at *
  grind

/-- Only the measured trace residual is used in the first-displacement
    sum, never the independent diagonal residual. -/
theorem weighted_center5 {I : Type w} {L : List I} {w c e t t' : I → R}
    {x x₀ A Δ β : R} (hx : 0≤x) (hx₀ : x₀^2=x^2) (hA : 0≤A) (hΔ : 0≤Δ)
    (hw : ∀ i ∈ L, 0≤w i) (hs : total L w=β)
    (ht : wNorm L w t t'≤A)
    (hc : ∀ i∈L, sqNorm (c i-x₀*t i) (e i-x₀*t' i)≤Δ*(9+sqNorm (t i) (t' i))) :
    wNorm L w c e ≤ (x*root A+root (Δ*(9*β+A)))^2 := by
  have hb : 0≤β := by rw [← hs]; exact total_nn L hw
  have hq := mul_nonneg hΔ (show 0≤9*β+A by grind)
  apply weighted_triangle (x := x₀) (t₁ := t) (t₂ := t') hw (nn _) (mul_nonneg hx (nn _))
  · rw [sq _ hq]
    have h1 : wNorm L w (fun i => c i-x₀*t i) (fun i => e i-x₀*t' i) ≤
        Δ*(9*total L w+wNorm L w t t') := by
      unfold wNorm
      rw [← total_scale L 9,← total_add,← total_scale]
      apply total_mono
      intro i hi
      have := mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)
      grind
    rw [hs] at h1
    have := mul_le_mul_of_nonneg_left ht hΔ
    grind
  · have H := mul_le_mul_of_nonneg_left ht (sq_nonneg (a:=x))
    have hsq := sq A hA
    grind

theorem point_center5 {x x₀ A Δ c e t t' : R} (hx : 0≤x) (hx₀ : x₀^2=x^2) (hT : 0≤A) (hΔ : 0≤Δ)
    (ht : sqNorm t t' ≤ A*A)
    (hc : sqNorm (c-x₀*t) (e-x₀*t')≤Δ*(9+sqNorm t t')) :
    root (sqNorm c e) ≤ x*A+root (Δ*(9+A*A)) := by
  have h0 := sqNorm_nn c e
  have hAA := mul_nonneg hT hT
  have hn := mul_nonneg hΔ (show 0≤9+A*A by grind)
  let a := x*A
  let b := root (Δ*(9+A*A))
  have hsa : x₀^2*sqNorm t t' ≤ a^2 := by
    have H := mul_le_mul_of_nonneg_left ht (sq_nonneg (a:=x))
    unfold a
    grind
  have hsb : sqNorm (c-x₀*t) (e-x₀*t')≤b^2 := by
    unfold b
    rw [sq _ hn]
    exact le_trans hc (mul_le_mul_of_nonneg_left (show 9+sqNorm t t'≤9+A*A by grind) hΔ)
  have ha0 : 0≤a := mul_nonneg hx hT
  have hb0 : 0≤b := nn _
  apply PPT.Finite.of_sq (show 0≤a+b by grind)
  rw [sq _ h0]
  have hw : ∀ i ∈ ([()] : List Unit), (0:R) ≤ (fun _ : Unit => 1) i := by
    intro i hi
    grind
  have h1 : wNorm [()] (fun _ : Unit => 1) (fun _ => c-x₀*t) (fun _ => e-x₀*t') ≤ b^2 := by
    simpa [wNorm,total,Semiring.one_mul,Semiring.add_zero] using hsb
  have h2 : x₀^2*wNorm [()] (fun _ : Unit => 1) (fun _ => t) (fun _ => t') ≤ a^2 := by
    simpa [wNorm,total,Semiring.one_mul,Semiring.add_zero] using hsa
  have H := weighted_triangle (L := [()]) (c₁ := fun _ => c) (c₂ := fun _ => e)
    (t₁ := fun _ => t) (t₂ := fun _ => t') hw hb0 ha0 h1 h2
  simpa [wNorm,total,Semiring.one_mul,Semiring.add_zero] using H

#print axioms odd_center5
#print axioms weighted_center5
#print axioms point_center5
end
end PPT.Five


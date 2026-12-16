import PPT.Four.Angles
import PPT.Four.AngularCoordinates
import PPT.Four.BoxCore
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The exactly oriented model scalar density and its positive box integral. -/
namespace PPT.Four.AngularMeasure

open PPT.Four.Angles PPT.Four.AngularCoordinates
open scoped BigOperators
open MeasureTheory
noncomputable section

theorem angularDensity_nonneg {n : Nat} (t : Fin n → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ Real.pi/2) : 0 ≤ angularDensity t := by
  unfold angularDensity
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _ => mul_nonneg (sq_nonneg _) ?_))
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht0 i]) (by linarith [ht1 i])

theorem angularDensity_smooth {n : Nat} :
    ContDiff ℝ ⊤ (fun t : Fin n → ℝ => angularDensity t) := by
  unfold angularDensity
  refine contDiff_const.mul (contDiff_prod (fun i _ => ?_))
  apply (radPrefix_smooth i.val).pow 2 |>.mul
  exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i))

def modelDensity (x : E) : ℝ :=
  angularDensity (chart x).1.1 * angularDensity (chart x).2.1.1 *
    angularDensity (chart x).2.2.1

theorem modelDensity_continuous : Continuous modelDensity := by
  unfold modelDensity
  apply Continuous.mul
  · exact (angularDensity_smooth.continuous.comp chart.continuous.fst.fst).mul
      (angularDensity_smooth.continuous.comp chart.continuous.snd.fst.fst)
  · exact angularDensity_smooth.continuous.comp chart.continuous.snd.snd.fst

theorem modelDensity_nonnegative {x : E} (h : x ∈ Set.Icc lower upper) : 0 ≤ modelDensity x := by
  exact mul_nonneg (mul_nonneg
      (angularDensity_nonneg _ (fun i => by simpa [lower] using h.1 (leftR i))
        (fun i => by simpa using h.2 (leftR i)))
      (angularDensity_nonneg _ (fun i => by simpa [lower] using h.1 (midR i))
        (fun i => by simpa using h.2 (midR i))))
    (angularDensity_nonneg _ (fun i => by simpa [lower] using h.1 (rightR i))
      (fun i => by simpa using h.2 (rightR i)))

theorem modelDensity_positive {x : E}
    (h : x ∈ Set.univ.pi (fun i => Set.Ioo (lower i) (upper i))) : 0 < modelDensity x := by
  have H (i : Fin 19) := (Set.mem_pi.mp h i (Set.mem_univ _))
  exact mul_pos (mul_pos
      (angularDensity_pos _ (fun i => by simpa [lower] using (H (leftR i)).1)
        (fun i => by simpa using (H (leftR i)).2))
      (angularDensity_pos _ (fun i => by simpa [lower] using (H (midR i)).1)
        (fun i => by simpa using (H (midR i)).2)))
    (angularDensity_pos _ (fun i => by simpa [lower] using (H (rightR i)).1)
      (fun i => by simpa using (H (rightR i)).2))

theorem modelDensity_integrable : IntegrableOn modelDensity (Set.Icc lower upper) :=
  modelDensity_continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem model_integral_pos : 0 < ∫ x in Set.Icc lower upper, modelDensity x :=
  PPT.Four.BoxCore.positive_box_integral lower upper lower_lt_upper _ modelDensity_integrable
    (fun _ hx => modelDensity_nonnegative hx) (fun _ hx => modelDensity_positive hx)

theorem weighted_integral_pos :
    0 < ∫ x in Set.Icc lower upper, (80:ℝ) * modelDensity x := by
  rw [MeasureTheory.integral_const_mul]
  exact mul_pos (by norm_num) model_integral_pos

end
end PPT.Four.AngularMeasure

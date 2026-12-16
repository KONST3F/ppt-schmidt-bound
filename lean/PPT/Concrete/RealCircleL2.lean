
import PPT.Concrete.DeterminantMoments

/-! Real Cauchy and triangle for normalized continuous circle averages. -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open PPT.Inertia PPT.Bridge.Exchange
noncomputable section

def circleRms (f : ℝ → ℝ) := Real.sqrt (avgReal (fun t => f t^2))

theorem circleRms_nn (f : ℝ → ℝ) : 0 ≤ circleRms f := Real.sqrt_nonneg _

theorem circleRms_sq (f : ℝ → ℝ) : circleRms f^2=avgReal (fun t => f t^2) :=
  Real.sq_sqrt (avgReal_nonneg (fun _ => sq_nonneg _))

private theorem mass_real (f : ℝ → ℝ) (hf : Continuous f) :
    (TestMean.mass ordinaryAverage (fun t => (f t:ℂ))).re=avgReal (fun t => f t^2) := by
  unfold TestMean.mass
  have he (t : ℝ) : PPT.Trace.sq (f t:ℂ) = ((f t^2:ℝ):ℂ) := by
    rw [square_complex,Complex.normSq_ofReal,pow_two]
  rw [funext he,ordinary_average_real (f:=fun t => f t^2) (hf.pow 2),Complex.ofReal_re]

private theorem cross_real_value (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (TestMean.cross ordinaryAverage (fun t => (f t:ℂ)) (fun t => (g t:ℂ))).re =
      2*avgReal (fun t => f t*g t) := by
  unfold TestMean.cross
  have he (t : ℝ) : (f t:ℂ)*PPT.bar (g t:ℂ)+(g t:ℂ)*PPT.bar (f t:ℂ) =
      ((2*(f t*g t):ℝ):ℂ) := by
    simp only [bar_complex,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [funext he,ordinary_average_real (f:=fun t => 2*(f t*g t)) (continuous_const.mul (hf.mul hg)),Complex.ofReal_re,avgReal_scale]

theorem avgReal_cauchy {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avgReal (fun t => f t*g t) ≤ circleRms f*circleRms g := by
  let L := complexCoordinates.toReadout
  have h := ordinaryAngles.toTestMean.cross_bound L
    (Complex.continuous_ofReal.comp hf) (Complex.continuous_ofReal.comp hg)
    (circleRms_nn f) (circleRms_nn g)
    ((circleRms_sq f).trans (mass_real f hf).symm)
    ((circleRms_sq g).trans (mass_real g hg).symm)
  change (TestMean.cross ordinaryAverage (fun t => (f t:ℂ)) (fun t => (g t:ℂ))).re ≤ _ at h
  rw [cross_real_value f g hf hg] at h
  linarith

theorem circleRms_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ t, 0 ≤ f t) (h : ∀ t, f t ≤ g t) :
    circleRms f ≤ circleRms g :=
  Real.sqrt_le_sqrt (avgReal_mono (hf.pow 2) (hg.pow 2) (fun t =>
    pow_le_pow_left₀ (h0 t) (h t) 2))

theorem circleRms_triangle {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    circleRms (fun t => f t+g t) ≤ circleRms f+circleRms g := by
  have h := avgReal_cauchy hf hg
  have H (t : ℝ) : (f t+g t)^2=(f t)^2+(g t)^2+2*(f t*g t) := by ring
  apply (sq_le_sq₀ (circleRms_nn _) (add_nonneg (circleRms_nn _) (circleRms_nn _))).mp
  rw [circleRms_sq,funext H,
    avgReal_add (f:=fun t => f t^2+g t^2) (g:=fun t => 2*(f t*g t))
      ((hf.pow 2).add (hg.pow 2)) (continuous_const.mul (hf.mul hg)),
    avgReal_add (f:=fun t => f t^2) (g:=fun t => g t^2) (hf.pow 2) (hg.pow 2),avgReal_scale,← circleRms_sq f,← circleRms_sq g]
  linarith

theorem circleRms_scale (c : ℝ) (hc : 0 ≤ c) (f : ℝ → ℝ) :
    circleRms (fun t => c*f t)=c*circleRms f := by
  unfold circleRms
  simp only [mul_pow,avgReal_scale,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

theorem circleRms_sum_le {ι : Type*} (p : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ p, Continuous (f i)) :
    circleRms (fun t => ∑ i ∈ p, f i t) ≤ ∑ i ∈ p, circleRms (f i) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp [circleRms,avgReal]
  | insert j p hj ih =>
    simp only [Finset.sum_insert hj]
    have hc := continuous_finsetSum p (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hjc := hf j (Finset.mem_insert_self _ _)
    exact (circleRms_triangle hjc hc).trans
      (add_le_add le_rfl (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

end
end PPT.Concrete


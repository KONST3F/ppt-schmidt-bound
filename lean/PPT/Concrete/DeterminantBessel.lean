
import PPT.Finite.Circle
import PPT.Concrete.OrdinaryDampedBound
import PPT.Concrete.DeterminantMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Circle Bessel estimates for the exponential-damped determinant

Finite Taylor polynomials have exactly the desired first three
coefficients. The real squared norm on a fixed circle passes to the
limit by ordinary interval dominated convergence.
-/

namespace PPT.Concrete

open scoped BigOperators Polynomial
open PPT.Finite.Phase Matrix Polynomial MeasureTheory Filter
open PPT.Inertia PPT.Bridge.Exchange
open Topology
noncomputable section

def wave (η : ℝ) (t : ℝ) : ℂ := (η:ℂ)*circle ordinaryAngles t

private theorem circle_continuous : Continuous (circle ordinaryAngles) :=
  circle_regular ordinaryAngles

theorem wave_continuous (η : ℝ) : Continuous (wave η) :=
  continuous_const.mul circle_continuous

theorem wave_norm (η t : ℝ) : ‖wave η t‖=|η| := by
  have hh := circle_unit ordinaryAngles t
  rw [square_complex] at hh
  have hh' := congrArg Complex.re hh
  simp only [Complex.ofReal_re,Complex.one_re] at hh'
  have he : ‖circle ordinaryAngles t‖=1 := by
    rw [← Complex.sq_norm] at hh'
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hh' : ‖circle ordinaryAngles t‖^2=(1:ℝ)^2)) with h | h
    · exact h
    · linarith [norm_nonneg (circle ordinaryAngles t)]
  rw [wave,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,he,mul_one]

private theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) :
    ordinaryAverage.eval (fun t => ∑ i ∈ s, f i t) =
      ∑ i ∈ s, ordinaryAverage.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ordinaryAverage.zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj,ordinaryAverage.add,ih]

theorem poly_coefficient_wave (p : ℂ[X]) (η : ℝ) (k : ℕ) :
    coefficientAt ordinaryAngles (fun t => p.eval (wave η t)) k = (η:ℂ)^k*p.coeff k := by
  classical
  have he (t : ℝ) : p.eval (wave η t) =
      ∑ i ∈ p.support, ((η:ℂ)^i*p.coeff i)*circle ordinaryAngles t^i := by
    rw [Polynomial.eval_eq_sum,Polynomial.sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [wave,mul_pow]
    ring
  calc
    _ = ∑ i ∈ p.support, ((η:ℂ)^i*p.coeff i)*coefficientAt ordinaryAngles
          (fun t => circle ordinaryAngles t^i) k := by
      unfold coefficientAt
      simp only [he,Finset.mul_sum,mean_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hh := coeff_scaled ordinaryAngles ((η:ℂ)^i*p.coeff i) (fun t => circle ordinaryAngles t^i) k
      unfold coefficientAt at hh
      convert hh using 2
    _ = _ := by
      simp only [circle_orthogonality]
      by_cases hk : k ∈ p.support
      · rw [Finset.sum_eq_single_of_mem k hk]
        · simp
        · intro i hi hk
          simp [Ne.symm hk]
      · rw [Polynomial.notMem_support_iff.mp hk,mul_zero]
        exact Finset.sum_eq_zero (fun i hi => by
          have hne : ¬k=i := fun h => hk (h ▸ hi)
          simp [hne])

private theorem poly_wave_continuous (p : ℂ[X]) (η : ℝ) :
    Continuous (fun t => p.eval (wave η t)) := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul ((wave_continuous η).pow i))

private theorem norm_mass_real (f : ℝ → ℂ) (hf : Continuous f) :
    (PPT.Inertia.TestMean.mass ordinaryAverage f).re = avgReal (fun t => Complex.normSq (f t)) := by
  change (ordinaryAverage.eval (fun t => PPT.Trace.sq (f t))).re = _
  rw [show (fun t => PPT.Trace.sq (f t))=(fun t => (Complex.normSq (f t):ℂ)) from
    funext (fun t => square_complex (f t)),ordinary_average_real (f:=fun t => Complex.normSq (f t)) (Complex.continuous_normSq.comp hf)]
  rfl

theorem poly_bessel_three_wave (p : ℂ[X]) (η : ℝ) :
    Complex.normSq (p.coeff 0) +
      (η^2)*Complex.normSq (p.coeff 1) +
      (η^4)*Complex.normSq (p.coeff 2) ≤
      avgReal (fun t => Complex.normSq (p.eval (wave η t))) := by
  have h := circle_bessel_three ordinaryAngles complexCoordinates.toReadout
    (fun t => p.eval (wave η t)) (poly_wave_continuous p η)
  change (PPT.Trace.sq (coefficientAt ordinaryAngles (fun t => p.eval (wave η t)) 0)).re +
      (PPT.Trace.sq (coefficientAt ordinaryAngles (fun t => p.eval (wave η t)) 1)).re +
      (PPT.Trace.sq (coefficientAt ordinaryAngles (fun t => p.eval (wave η t)) 2)).re ≤ _ at h
  change _ ≤ (PPT.Inertia.TestMean.mass ordinaryAverage (fun t => p.eval (wave η t))).re at h
  simp only [poly_coefficient_wave,square_complex,Complex.ofReal_re,Complex.normSq_mul,
    map_pow,Complex.normSq_ofReal, norm_mass_real _ (poly_wave_continuous p η)] at h
  convert h using 1; ring

private theorem exp_sum_limit (x : ℂ) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, x^j/(j.factorial:ℂ)) atTop (𝓝 (Complex.exp x)) := by
  rw [Complex.exp_def]
  exact (Complex.exp' x).tendsto_limit

private theorem exp_sum_norm_le (x : ℂ) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, x^j/(j.factorial:ℂ)‖ ≤ Real.exp ‖x‖ := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖x^j/(j.factorial:ℂ)‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range n, ‖x‖^j/(j.factorial:ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Complex.norm_div,Complex.norm_pow,Complex.norm_natCast]
    _ ≤ _ := Real.sum_le_exp_of_nonneg (norm_nonneg _) n

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem damped_mean_limit (M : Matrix ι ι ℂ) (b : ℂ) (η : ℝ) :
    Tendsto (fun n => avgReal (fun t => Complex.normSq ((dampedLine M b n).eval (wave η t))))
      atTop (𝓝 (avgReal (fun t => Complex.normSq (analyticLine M b (wave η t))))) := by
  let g := fun t => (1+wave η t • M).det
  have hg (t : ℝ) : g t = (detUnit M).eval (wave η t) := (detUnit_eval _ _).symm
  have hgc : Continuous g := by
    rw [show g=(fun t => (detUnit M).eval (wave η t)) from funext hg]
    exact poly_wave_continuous _ _
  let F := fun n t => Complex.normSq ((dampedLine M b n).eval (wave η t))
  let f := fun t => Complex.normSq (analyticLine M b (wave η t))
  let B := fun t => Complex.normSq (g t)*(Real.exp (‖b‖*|η|))^2
  have hb : ∀ n t, ‖F n t‖ ≤ B t := by
    intro n t
    change ‖Complex.normSq ((dampedLine M b n).eval (wave η t))‖ ≤ _
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _),dampedLine_eval,Complex.normSq_mul]
    change Complex.normSq (g t)*Complex.normSq _ ≤ _
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    rw [← Complex.sq_norm]
    have h := exp_sum_norm_le (-b*wave η t) n
    rw [Complex.norm_mul,norm_neg,wave_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hf : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    intro t
    have H := ((Complex.continuous_normSq.tendsto _).comp
      ((exp_sum_limit (-b*wave η t)).const_mul (g t)))
    simpa only [F,f,Function.comp_def,dampedLine_eval,analyticLine,g] using H
  have hi := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (f:=f) (F:=F) (a:=-Real.pi) (b:=Real.pi) (μ:=volume) B
    (Eventually.of_forall (fun n =>
      (Complex.continuous_normSq.comp (poly_wave_continuous (dampedLine M b n) η)).aestronglyMeasurable))
    (Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun t _ => hb n t)))
    (((Complex.continuous_normSq.comp hgc).mul continuous_const).intervalIntegrable _ _)
    (Filter.Eventually.of_forall (fun t _ => hf t))
  exact hi.const_mul ((2*Real.pi)⁻¹)

theorem damped_circle_bessel (M : Matrix ι ι ℂ) (b : ℂ) (η : ℝ) :
    1+η^2*Complex.normSq (M.trace-b)+
      (η^4/4)*Complex.normSq ((M.trace-b)^2-(M*M).trace) ≤
      avgReal (fun t => Complex.normSq (analyticLine M b (wave η t))) := by
  apply ge_of_tendsto (damped_mean_limit M b η)
  filter_upwards [eventually_gt_atTop 2] with n hn
  have h := poly_bessel_three_wave (dampedLine M b n) η
  obtain ⟨h0,h1,h2⟩ := dampedLine_jet M b (by omega : 3 ≤ n)
  have h2' : (dampedLine M b n).coeff 2 = ((M.trace-b)^2-(M*M).trace)/2 := by
    apply (eq_div_iff (by norm_num : (2:ℂ)≠0)).mpr
    rwa [mul_comm]
  rw [h0,h1,h2',Complex.normSq_one,Complex.normSq_div] at h
  norm_num at h
  convert h using 1; ring

end
end PPT.Concrete


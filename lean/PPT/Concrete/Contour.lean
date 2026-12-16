import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators Topology
open Complex Metric Set Filter MeasureTheory Real

noncomputable section

def circleNorm : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem circleNorm_ne : circleNorm≠0 := by
  unfold circleNorm
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem cauchy_coeff_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1)) :
    circleAverage (fun w => conj w * f w) 0 1 = deriv f 0 := by
  have hd := hf.deriv_eq_smul_circleIntegral (by norm_num : (0:ℝ)<1)
  have he : EqOn (fun z : ℂ => (z-0)⁻¹ • (conj z * f z))
      (fun z => (1/(z-0)^2) • f z) (sphere 0 1) := by
    intro z hz
    have hu : ‖z‖=1 := by simpa [mem_sphere,dist_zero_right] using hz
    simp only [sub_zero,← Complex.inv_eq_conj hu,smul_eq_mul,one_div,pow_two]
    rw [mul_inv_rev,mul_assoc]
  rw [circleAverage_eq_circleIntegral one_ne_zero,
    circleIntegral.integral_congr zero_le_one he,hd,smul_smul]
  change (circleNorm⁻¹ * circleNorm) • deriv f 0 = deriv f 0
  rw [inv_mul_cancel₀ circleNorm_ne,one_smul]

theorem cauchy_support_unit {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1)) :
    ∃ w : ℂ, ‖w‖=1 ∧ (deriv f 0).re ≤ (conj w * f w).re := by
  let g : ℂ → ℂ := fun z => conj z*f z
  have hcg : ContinuousOn g (sphere 0 1) :=
    (Complex.continuous_conj.continuousOn).mul (hf.continuousOn.mono sphere_subset_closedBall)
  have hc : ContinuousOn (fun z => (g z).re) (sphere 0 1) :=
    Complex.continuous_re.comp_continuousOn hcg
  obtain ⟨w,hw,hmax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
    ⟨1,by simp⟩ hc
  refine ⟨w,by simpa [mem_sphere,dist_zero_right] using hw,?_⟩
  have hm := circleAverage_mono_on_of_le_circle (hc.circleIntegrable zero_le_one)
    (fun z hz => hmax (by simpa using hz))
  rw [show (fun z => (g z).re) = Complex.reCLM ∘ g from rfl,
    ContinuousLinearMap.circleAverage_comp_comm _ (hcg.circleIntegrable zero_le_one)] at hm
  change (circleAverage g 0 1).re ≤ (g w).re at hm
  rwa [cauchy_coeff_one hf] at hm

/-- Local holomorphy and differentiation of a parameter-dependent contour integral.
Continuity of the partial derivative on an open neighborhood of the compact
contour supplies one uniform domination bound. -/
theorem parameter_derivative {c x : ℂ} {r : ℝ} (hr : 0 < r)
    {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {F F' : ℂ → ℂ → ℂ}
    (hf : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) U)
    (hf' : ContinuousOn (fun p : ℂ × ℂ => F' p.1 p.2) U)
    (hder : ∀ p : ℂ × ℂ, p∈U → HasDerivAt (fun y => F y p.2) (F' p.1 p.2) p.1)
    (hpos : ∀ z ∈ sphere c r, (x,z)∈U) :
    HasDerivAt (fun y => ∮ z in C(c,r), F y z) (∮ z in C(c,r), F' x z) x := by
  let S := sphere c r
  let hxF (y : ℂ) (h : ∀ z ∈ S, (y,z)∈U) : ContinuousOn (F y) S :=
    hf.comp ((continuous_const.prodMk continuous_id).continuousOn) h
  let hxF' (y : ℂ) (h : ∀ z ∈ S, (y,z)∈U) : ContinuousOn (F' y) S :=
    hf'.comp ((continuous_const.prodMk continuous_id).continuousOn) h
  have hS : S.Nonempty := ⟨circleMap c r 0, by simp [S,hr.le]⟩
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere c r).exists_isMaxOn hS (hxF' x hpos).norm
  let b := ‖F' x z₀‖+1
  have hu : ∀ᶠ y in 𝓝 x, ∀ z ∈ S, (y,z)∈U ∧ ‖F' y z‖<b := by
    apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
    intro z hz
    have hp := hU.mem_nhds (hpos z hz)
    have hq := (hf'.continuousAt hp).norm
    have hlt : ‖F' x z‖ < b := lt_of_le_of_lt (hmax hz) (by unfold b; linarith)
    have hpp : ∀ᶠ p in 𝓝 (x,z), p∈U := hp
    exact hpp.and (hq.eventually (gt_mem_nhds hlt))
  let T := {y : ℂ | ∀ z ∈ S, (y,z)∈U ∧ ‖F' y z‖<b}
  have hT : T∈𝓝 x := hu
  have hdom (y : ℂ) (ht : y∈T) : ∀ z ∈ S, (y,z)∈U :=
    fun z hz => (ht z hz).1
  apply (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => b) hT ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hT] with y hy
    simpa only [uIoc_of_le Real.two_pi_pos.le] using ((hxF y (hdom y hy)).circleIntegrable hr.le).aestronglyMeasurable
  · exact (hxF x hpos).circleIntegrable hr.le
  · simpa only [uIoc_of_le Real.two_pi_pos.le] using ((hxF' x hpos).circleIntegrable hr.le).aestronglyMeasurable
  · intro z hz y hy
    rw [abs_of_pos hr] at hz
    exact (hy z hz).2.le
  · exact circleIntegrable_const b c r
  · intro z hz y hy
    rw [abs_of_pos hr] at hz
    exact hder (y,z) (hdom y hy z hz)

end
end PPT.Concrete

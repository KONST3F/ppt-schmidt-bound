import PPT.Concrete.Contour

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators
open Complex Metric Set Filter MeasureTheory

noncomputable section
local instance {p : Prop} : Decidable p := Classical.propDecidable p

theorem disjoint_closed_of_outside {c z : ℂ} {r : ℝ}
    (hu : z ∉ sphere c r) (ho : z ∉ ball c r) : z ∉ closedBall c r := by
  intro hz
  have hc := mem_closedBall.mp hz
  rcases hc.lt_or_eq with h | h
  · exact ho (mem_ball.mpr h)
  · exact hu (mem_sphere.mpr h)

theorem sub_pole_ne {c z : ℂ} {r : ℝ} (hz : z ∉ sphere c r) {w : ℂ}
    (hw : w∈sphere c r) : w-z≠0 := by
  intro h
  exact hz ((sub_eq_zero.mp h) ▸ hw)

theorem cauchy_simple {c z : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (closedBall c r))
    (hz : z∉sphere c r) :
    circleNorm⁻¹ * (∮ w in C(c,r), g w/(w-z)) =
      if z∈ball c r then g z else 0 := by
  classical
  by_cases hi : z∈ball c r
  · rw [ite_eq_left hi]
    rw [show (fun w => g w/(w-z)) = (fun w => (w-z)⁻¹ * g w) from funext fun _ =>
      div_eq_inv_mul _ _]
    have he' : (∮ w in C(c,r), (w-z)⁻¹ * g w)=circleNorm*g z := by
      simpa only [smul_eq_mul,circleNorm] using hg.circleIntegral_sub_inv_smul hi
    rw [he',← mul_assoc,inv_mul_cancel₀ circleNorm_ne,one_mul]
  · rw [ite_eq_right hi]
    have hn := disjoint_closed_of_outside hz hi
    have hdiff : DifferentiableOn ℂ (fun w => g w/(w-z)) (closedBall c r) :=
      hg.div ((differentiable_id.sub_const z).differentiableOn)
        (fun w hw h => hn (sub_eq_zero.mp h ▸ hw))
    rw [(hdiff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,mul_zero]

theorem cauchy_double {c z : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (closedBall c r))
    (hz : z∉sphere c r) :
    circleNorm⁻¹ * (∮ w in C(c,r), g w/(w-z)^2) =
      if z∈ball c r then deriv g z else 0 := by
  classical
  by_cases hi : z∈ball c r
  · rw [ite_eq_left hi]
    have he := hg.circleIntegral_one_div_sub_pow_smul 1 hi
    have he' : (∮ w in C(c,r), (1/(w-z)^2)*g w) = circleNorm * deriv g z := by
      simpa [circleNorm,smul_eq_mul,iteratedDeriv_one] using he
    rw [show (fun w => g w/(w-z)^2) = (fun w => (1/(w-z)^2) * g w) from funext fun _ => by
      simp [div_eq_mul_inv,mul_comm],he',← mul_assoc,inv_mul_cancel₀ circleNorm_ne,one_mul]
  · rw [ite_eq_right hi]
    have hn := disjoint_closed_of_outside hz hi
    have hdiff : DifferentiableOn ℂ (fun w => g w/(w-z)^2) (closedBall c r) :=
      hg.div ((differentiable_id.sub_const z).pow 2).differentiableOn
        (fun w hw => pow_ne_zero _ (fun h => hn (sub_eq_zero.mp h ▸ hw)))
    rw [(hdiff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,mul_zero]

end
end PPT.Concrete

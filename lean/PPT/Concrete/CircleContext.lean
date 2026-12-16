
import PPT.Concrete.CurveLinearBound
import PPT.Concrete.RealTiltWide

/-! Common ordinary analytic data for both the d=5 and d≥6 normalized
pencils. The d=5 constructor discharges every record field. -/
namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia PencilCoeff
noncomputable section

variable {n : ℕ}

structure CircleContext (P : NormalizedPencil n) where
  dim : 2<n
  alpha_pos : 0<1-PPT.Inertia.defect complexCoordinates (P.Y 0)
  nonzero_re : ∀ i, (P.z i).re≠0
  R : ℝ→CMat n
  continuousR : Continuous R
  right_inv : ∀ t, circleMatrix (P.Y 0) t*R t=1
  traceRot : ∀ t, (R t*turningMatrix (P.Y 0) t).trace =
    ∑ i, scalarTurn (Real.cos t) (Real.sin t) (P.z i)
  radius : |P.meanLeading.im|≤31/100

namespace CircleContext

variable {P : NormalizedPencil n}

def alpha (_T : CircleContext P) := 1-PPT.Inertia.defect complexCoordinates (P.Y 0)

theorem inverseCircleTilt_continuous (T : CircleContext P) :
    Continuous P.inverseCircleTilt :=
  inverseTilt_continuous (by have := T.dim; omega) _ _ P.leading_charpoly (T.nonzero_re)

theorem inverseCircleTilt_pos (T : CircleContext P) (t : ℝ) :
    0 < P.inverseCircleTilt t := by
  unfold NormalizedPencil.inverseCircleTilt inverseTilt
  exact div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr
    (circle_det_nonzero _ _ P.leading_charpoly (T.nonzero_re) t))

theorem inverseCircleTilt_moments (T : CircleContext P) :
    avgReal P.inverseCircleTilt ≤ 1/Real.sqrt T.alpha ∧
    avgReal (fun t => P.inverseCircleTilt t^2) ≤ (rootMoment T.alpha)^2 := by
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  have he : T.alpha=1-δ := rfl
  have hm := inverseTilt_moments (by have := T.dim; omega : 0<n) (P.Y 0) P.z P.leading_charpoly P.leading_disk
    (T.nonzero_re) P.spectral_defect_eq ((sub_pos.mp T.alpha_pos))
  refine ⟨?_,?_⟩
  · rw [he]
    exact hm.1
  · have hx : 0 < Real.sqrt T.alpha := Real.sqrt_pos.mpr (T.alpha_pos)
    have hsq : (Real.sqrt T.alpha)^2=T.alpha := Real.sq_sqrt (T.alpha_pos).le
    have hα := T.alpha_pos
    change 0<T.alpha at hα
    have hh : (rootMoment T.alpha)^2 = (2-δ)/(2*(Real.sqrt T.alpha)^3) := by
      change (Real.sqrt ((1+T.alpha)/(2*T.alpha*Real.sqrt T.alpha)))^2 = _
      rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
      have hδa : 1+T.alpha = 2-δ := by rw [he]; ring
      have hh₁ : 2*T.alpha*Real.sqrt T.alpha=2*(Real.sqrt T.alpha)^3 := by
        linear_combination (-2*Real.sqrt T.alpha)*hsq
      rw [hδa,hh₁]
    rw [hh,he]
    exact hm.2



theorem sum_linear_identity (T : CircleContext P) (θ : ℝ) :
    curveLinear P.Y θ (T.R θ) =
      2*PencilCoeff.ip P.Y (base θ) (turn θ)+
        ∑ i, localLinearErr (Real.cos θ) (Real.sin θ) (P.z i) := by
  let a := Real.cos θ
  let s := Real.sin θ
  let I₀ := PencilCoeff.ip P.Y (base θ) (turn θ)
  have h₁ : ∑ i, ((2*a*s*(P.z i).im*(P.z i).re:ℝ):ℂ)=0 := by
    rw [← Complex.ofReal_sum]
    have h : (∑ i, 2*a*s*(P.z i).im*(P.z i).re) =
        2*a*s*(∑ i, (P.z i).im*(P.z i).re) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h,P.sum_cross_im_zero,mul_zero,Complex.ofReal_zero]
  have h₂ : (∑ i, (((a^2:ℝ):ℂ)*P.z i+((s^2:ℝ):ℂ)*star (P.z i))) = (n:ℂ)*I₀ := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,←Finset.mul_sum]
    have htr := spectral_trace_of_char (P.Y 0) P.z P.leading_charpoly
    have hc : (∑ i, star (P.z i))=conj (∑ i, P.z i) := (map_sum (starRingEnd ℂ) _ _).symm
    rw [hc,← htr]
    unfold I₀
    rw [cross_base_turn]
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (show 0<n by have := T.dim; omega).ne'
    dsimp only [a,s]
    field_simp [hn]
  unfold curveLinear mixedDamp
  rw [T.traceRot θ]
  change (∑ i, scalarTurn a s (P.z i))-((n:ℂ)-2)*I₀ =
      2*I₀+∑ i, localLinearErr a s (P.z i)
  simp only [localLinearErr,Finset.sum_sub_distrib,h₁,h₂,sub_zero]
  ring

theorem curveLinear_bound (T : CircleContext P) (θ : ℝ) :
    ‖curveLinear P.Y θ (T.R θ)‖ ≤ 2*‖P.meanLeading‖+
      (11/10:ℝ)*∑ i, singleDefect (P.z i)/‖scalarDen (Real.cos θ) (Real.sin θ) (P.z i)‖ := by
  rw [T.sum_linear_identity θ]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_left (P.leading_cross_bound θ) (by norm_num))
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_div_assoc]
  exact localLinear_bound (Real.cos_sq_add_sin_sq θ) (T.nonzero_re i) (P.leading_disk i)
    ((P.defect_each_le i).trans ((sub_pos.mp T.alpha_pos)).le)



end CircleContext
end
end PPT.Concrete


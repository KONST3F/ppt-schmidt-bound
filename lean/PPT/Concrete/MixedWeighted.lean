
import PPT.Concrete.CurveLinearBound
import PPT.Concrete.RealCircleL2

/-! The mixed inverse-weight linear error in ordinary angular L². -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia
open PPT.Analytic.DefectConcentration
noncomputable section

variable {n : ℕ}

private def positiveRe (z : ℂ) : ℂ := ⟨|z.re|,z.im⟩

private theorem positiveRe_norm (z : ℂ) : Complex.normSq (positiveRe z)=Complex.normSq z := by
  simp only [Complex.normSq_apply,positiveRe,← pow_two,sq_abs]

private theorem positiveRe_defect (z : ℂ) : singleDefect (positiveRe z)=singleDefect z := by
  rw [singleDefect_eq,singleDefect_eq,positiveRe_norm]
  rfl

private theorem positiveRe_inv (z : ℂ) : inverseAngular (positiveRe z)=inverseAngular z := by
  funext t
  unfold inverseAngular
  rw [angularDenNorm _ _ _ (Real.cos_sq_add_sin_sq _),
    angularDenNorm _ _ _ (Real.cos_sq_add_sin_sq _),positiveRe_norm]
  rfl

namespace NormalizedPencil

theorem single_inverse_fourth (P : NormalizedPencil n) (hd : 6 ≤ n) (i : Fin n) :
    avgReal (fun t => inverseAngular (P.z i) t^2) ≤ (rootMoment (P.balanced hd).α)^2 := by
  let z := P.z i
  let Z := positiveRe z
  let δ₁ := singleDefect z
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  let α := (P.balanced hd).α
  let s := Real.sqrt α
  let h := 1-Complex.normSq Z
  let U := avgReal (inverseAngular Z)
  let V := avgReal (fun t => inverseAngular Z t^2)
  let M := (rootMoment α)^2
  have hr : 0<Z.re := abs_pos.mpr (P.eigen_re_ne_zero hd i)
  have hS : s^2=1-δ := Real.sq_sqrt (P.alpha_pos hd).le
  have hss : s^2=α := Real.sq_sqrt (P.alpha_pos hd).le
  have hs : 0<s := Real.sqrt_pos.mpr (P.alpha_pos hd)
  have hhh : h≤δ₁ := by
    change 1-Complex.normSq Z≤singleDefect z
    rw [positiveRe_norm,singleDefect_eq]
    nlinarith [sq_nonneg z.im]
  have hX : 2*Z.re^2=2-δ₁-h := by
    rw [show δ₁=singleDefect Z from (positiveRe_defect z).symm]
    unfold h
    rw [singleDefect,Complex.normSq_apply,Complex.mul_re]
    ring
  obtain ⟨hU,hV⟩ := single_inverse_moments Z hr
  have hV' : 2*Z.re^3*V=2-h := by
    dsimp only [V,h]
    linarith
  have hM : 2*s^3*M=1+s^2 := by
    have H := (rootMoment_spec (P.alpha_pos hd)).2
    change 2*α*s*M=1+α at H
    linear_combination H + (2*s*M-1)*hss
  have result := single_budget (P.defect_each_nonneg i) (P.defect_each_le i)
    hhh hr hs hX hS hU hV' hM
  simpa only [V,Z,positiveRe_inv] using result.2

theorem resolvent_continuous (P : NormalizedPencil n) (hd : 6 ≤ n) :
    Continuous (P.resolventNative hd) := by
  have H := (P.balanced hd).angular_test ordinaryAngles hd (fun t i => rfl)
  exact continuous_pi (fun i => continuous_pi (fun j => H i j))

theorem curveLinear_continuous (P : NormalizedPencil n) (hd : 6 ≤ n) :
    Continuous (fun t => curveLinear P.Y t (P.resolventNative hd t)) := by
  unfold curveLinear mixedDamp
  simp only [PencilCoeff.cross_base_turn]
  have hturn : Continuous (fun t => turningMatrix (P.Y 0) t) := by
    unfold turningMatrix
    fun_prop
  have hp : Continuous (fun t => (P.resolventNative hd t*turningMatrix (P.Y 0) t).trace) :=
    ((P.resolvent_continuous hd).mul hturn).matrix_trace
  exact hp.sub (by fun_prop)

def normInverse (z : ℂ) (t : ℝ) :=
  ‖scalarDen (Real.cos t) (Real.sin t) z‖⁻¹

theorem normInverse_continuous (z : ℂ) (hr : z.re≠0) : Continuous (normInverse z) := by
  unfold normInverse
  apply Continuous.inv₀
  · unfold scalarDen
    fun_prop
  · intro t
    exact norm_ne_zero_iff.mpr (scalarDen_ne (Real.cos_sq_add_sin_sq t) hr)

theorem normInverse_sq (z : ℂ) (t : ℝ) : normInverse z t ^ 2 = inverseAngular z t := by
  rw [normInverse,inv_pow,Complex.sq_norm,inverseAngular]

theorem curveLinear_weighted_bound (P : NormalizedPencil n) (hd : 6 ≤ n) :
    let α := (P.balanced hd).α
    let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
    let M := rootMoment α
    let A := Real.sqrt (1/Real.sqrt α)
    avgReal (fun t => Complex.normSq (curveLinear P.Y t (P.resolventNative hd t))*P.inverseCircleTilt t)
      ≤ (2*‖P.meanLeading‖*A+(11/10:ℝ)*δ*M)^2 := by
  let α := (P.balanced hd).α
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  let M := rootMoment α
  let A := Real.sqrt (1/Real.sqrt α)
  let S := P.inverseCircleTilt
  let J := fun t => Real.sqrt (S t)
  let ell := fun t => curveLinear P.Y t (P.resolventNative hd t)
  let f := fun t => J t*‖ell t‖
  let g := fun t => (2*‖P.meanLeading‖)*J t
  let w := fun i : Fin n => (11/10:ℝ)*singleDefect (P.z i)
  let b := fun i t => J t*normInverse (P.z i) t
  let v := fun i t => w i*b i t
  let Z := fun t => g t+∑ i, v i t
  have hSn : ∀ t, 0≤S t := fun t => (P.inverseCircleTilt_pos hd t).le
  have hSc : Continuous S := P.inverseCircleTilt_continuous hd
  have hJ : Continuous J := Real.continuous_sqrt.comp hSc
  have hf : Continuous f := hJ.mul ((P.curveLinear_continuous hd).norm)
  have hg : Continuous g := continuous_const.mul hJ
  have hi (i : Fin n) : Continuous (b i) := hJ.mul (normInverse_continuous _ (P.eigen_re_ne_zero hd i))
  have hv (i : Fin n) : Continuous (v i) := continuous_const.mul (hi i)
  have hZ : Continuous Z := hg.add (continuous_finsetSum _ (fun i _ => hv i))
  have hdom (t : ℝ) : f t ≤ Z t := by
    have hh := mul_le_mul_of_nonneg_left (P.curveLinear_bound hd t) (Real.sqrt_nonneg (S t))
    unfold f Z g v b w
    change J t*‖ell t‖ ≤ 2*‖P.meanLeading‖*J t+∑ i, 11/10*singleDefect (P.z i)*
      (J t*normInverse (P.z i) t)
    have he : J t*(2*‖P.meanLeading‖+11/10*∑ i, singleDefect (P.z i)/
        ‖scalarDen (Real.cos t) (Real.sin t) (P.z i)‖) =
        2*‖P.meanLeading‖*J t+∑ i, 11/10*singleDefect (P.z i)*(J t*normInverse (P.z i) t) := by
      rw [_root_.mul_add]
      congr 1
      · ring
      · rw [← mul_assoc,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        unfold normInverse
        ring
    rw [← he]
    exact hh
  have hrms := circleRms_mono hf hZ (fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hdom
  have hJr : circleRms J≤A := by
    unfold circleRms A
    apply Real.sqrt_le_sqrt
    simp only [J,Real.sq_sqrt (hSn _)]
    exact (P.inverseCircleTilt_moments hd).1
  have hM : 0≤M := (rootMoment_spec (P.alpha_pos hd)).1
  have hbi (i : Fin n) : circleRms (b i)≤M := by
    apply (sq_le_sq₀ (circleRms_nn _) hM).mp
    rw [circleRms_sq]
    have hsq (t : ℝ) : b i t^2=S t*inverseAngular (P.z i) t := by
      unfold b
      rw [mul_pow, normInverse_sq]
      change (Real.sqrt (S t))^2*inverseAngular (P.z i) t=_
      rw [Real.sq_sqrt (hSn t)]
    rw [funext hsq]
    have h := avgReal_cauchy hSc (inverseAngular_continuous _ (P.eigen_re_ne_zero hd i))
    have hz : circleRms S ≤ M := by
      apply (sq_le_sq₀ (circleRms_nn _) hM).mp
      rw [circleRms_sq]
      exact (P.inverseCircleTilt_moments hd).2
    have hi' : circleRms (inverseAngular (P.z i)) ≤ M := by
      apply (sq_le_sq₀ (circleRms_nn _) hM).mp
      rw [circleRms_sq]
      exact P.single_inverse_fourth hd i
    exact h.trans (by
      rw [pow_two]
      exact mul_le_mul hz hi' (circleRms_nn _) hM)
  have hgi : circleRms g ≤ 2*‖P.meanLeading‖*A := by
    rw [show circleRms g=(2*‖P.meanLeading‖)*circleRms J from
      circleRms_scale _ (by positivity) _]
    exact mul_le_mul_of_nonneg_left hJr (by positivity)
  have hvi (i : Fin n) : circleRms (v i) ≤ w i*M := by
    have hwi : 0≤w i := mul_nonneg (by norm_num) (P.defect_each_nonneg i)
    rw [show circleRms (v i)=w i*circleRms (b i) from circleRms_scale _ hwi _]
    exact mul_le_mul_of_nonneg_left (hbi i) hwi
  have hsum : (∑ i, w i*M)=(11/10:ℝ)*δ*M := by
    simp only [w,← Finset.sum_mul,← Finset.mul_sum]
    rw [← defect_list_fin,P.spectral_defect_eq]
  have hsumR := (circleRms_sum_le Finset.univ v (fun i _ => hv i)).trans
    (Finset.sum_le_sum (fun i _ => hvi i))
  rw [hsum] at hsumR
  have hr : circleRms f ≤ 2*‖P.meanLeading‖*A+(11/10:ℝ)*δ*M :=
    hrms.trans ((circleRms_triangle hg (continuous_finsetSum _ (fun i _ => hv i))).trans
      (add_le_add hgi hsumR))
  have hsq := pow_le_pow_left₀ (circleRms_nn f) hr 2
  have he (t : ℝ) : f t^2=Complex.normSq (ell t)*S t := by
    unfold f J
    rw [mul_pow,Real.sq_sqrt (hSn t),Complex.sq_norm,mul_comm]
  rw [circleRms_sq,funext he] at hsq
  exact hsq

end NormalizedPencil
end
end PPT.Concrete


import PPT.Concrete.LocalCauchy
import PPT.Concrete.ResolventTrace

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex Metric Set Filter MeasureTheory
noncomputable section
local instance {p : Prop} : Decidable p := Classical.propDecidable p
variable {n : Nat}

def spectralContour (D B : CMat n) (c : ℂ) (R : ℝ) (g : ℂ → ℂ) (r : ℂ) :=
  circleNorm⁻¹ * ∮ w in C(c,R), g w * (resolvent D B r w).trace

theorem scalar_matrix (w : ℂ) : Matrix.scalar (Fin n) w=w • (1:CMat n) := by
  rw [Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]

theorem contour_unit_of_roots (D B : CMat n) (r : ℂ) (c : ℂ) (R : ℝ) (z : Fin n → ℂ)
    (hz : (D+r • B).charpoly.roots=(Finset.univ : Finset (Fin n)).val.map z)
    (hne : ∀ i, z i ∉ sphere c R) :
    ∀ w ∈ sphere c R, IsUnit (resolventArg D B r w) := by
  intro w hw
  change IsUnit (w • (1:CMat n)-(D+r • B))
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← scalar_matrix,← Matrix.eval_charpoly]
  apply isUnit_iff_ne_zero.mpr
  intro he
  have hh := (Polynomial.mem_roots ((D+r • B).charpoly_monic.ne_zero)).2 he
  rw [hz] at hh
  obtain ⟨i,hi,hi'⟩ := Multiset.mem_map.mp hh
  exact hne i (hi'.symm ▸ hw)

theorem spectralContour_value (D B : CMat n) (r : ℂ) (c : ℂ) (R : ℝ) (g : ℂ → ℂ)
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (closedBall c R)) (z : Fin n → ℂ)
    (hz : (D+r • B).charpoly.roots = (Finset.univ : Finset (Fin n)).val.map z)
    (hne : ∀ i, z i ∉ sphere c R) :
    spectralContour D B c R g r =
      ∑ i, if z i ∈ ball c R then g (z i) else 0 := by
  classical
  have hunit := contour_unit_of_roots D B r c R z hz hne
  have he (w : ℂ) (hw : w∈sphere c R) :
      g w * (resolvent D B r w).trace = ∑ i, g w/(w-z i) := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hunit w hw)
    change IsUnit ((w • 1-(D+r • B)).det) at hu
    rw [← scalar_matrix,← Matrix.eval_charpoly] at hu
    change g w * ((w • 1-(D+r • B))⁻¹).trace = _
    rw [resolvent_trace_sum (D+r • B) w (isUnit_iff_ne_zero.mp hu) z hz,
      Finset.mul_sum]
    simp only [div_eq_mul_inv]
  unfold spectralContour
  rw [circleIntegral.integral_congr hR.le he, circleIntegral.integral_fun_sum,
    Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _=>cauchy_simple hR hg (hne i)
  · intro i _
    exact ((hg.continuousOn.mono sphere_subset_closedBall).div
      (continuous_id.sub continuous_const).continuousOn
      (fun _ hw => sub_pole_ne (hne i) hw)).circleIntegrable hR.le

theorem spectralContour_derivative (D B : CMat n) (r : ℂ) (c : ℂ) (R : ℝ) (g : ℂ → ℂ)
    (hR : 0 < R) {T : Set ℂ} (hT : IsOpen T) (hg : ContinuousOn g T)
    (hc : sphere c R ⊆ T)
    (hunit : ∀ w∈sphere c R, IsUnit (resolventArg D B r w)) :
    HasDerivAt (spectralContour D B c R g)
      (circleNorm⁻¹ * ∮ w in C(c,R), g w*(resolventDerivative D B r w).trace) r := by
  let Ω := {p : ℂ × ℂ | IsUnit (resolventArg D B p.1 p.2)} ∩ Prod.snd ⁻¹' T
  have hΩ : IsOpen Ω := (isOpen_resolvent D B).inter (hT.preimage continuous_snd)
  have hg' : ContinuousOn (fun p : ℂ × ℂ => g p.2) Ω :=
    hg.comp continuous_snd.continuousOn (fun _ h => h.2)
  have h1 : ContinuousOn (fun p : ℂ × ℂ => g p.2 * (resolvent D B p.1 p.2).trace) Ω :=
    hg'.mul ((continuousOn_resolvent_trace D B).mono inter_subset_left)
  have h2 : ContinuousOn (fun p : ℂ × ℂ => g p.2 * (resolventDerivative D B p.1 p.2).trace) Ω :=
    hg'.mul ((continuousOn_resolventDerivative_trace D B).mono inter_subset_left)
  have hP := parameter_derivative (F:=fun r w=>g w*(resolvent D B r w).trace)
    (F':=fun r w=>g w*(resolventDerivative D B r w).trace) hR hΩ h1 h2
    (fun p hp => (hasDerivAt_resolvent_trace D B p.1 p.2 hp.1).const_mul (g p.2)) (fun w hw => ⟨hunit w hw,hc hw⟩)
  exact hP.const_mul circleNorm⁻¹

theorem spectralContour_derivative_diag
    (D B V W : CMat n) (z : Fin n → ℂ) (c : ℂ) (R : ℝ) (g : ℂ → ℂ)
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (closedBall c R))
    {T : Set ℂ} (hT : IsOpen T) (hgc : ContinuousOn g T) (hc : sphere c R ⊆ T)
    (hWV : W*V=1) (hD : D=V*Matrix.diagonal z*W)
    (hne : ∀ i, z i ∉ sphere c R)
    (hunit : ∀ w∈sphere c R, IsUnit (resolventArg D B 0 w)) :
    HasDerivAt (spectralContour D B c R g)
      (∑ i, if z i∈ball c R then (W*B*V) i i * deriv g (z i) else 0) 0 := by
  classical
  have h := spectralContour_derivative D B 0 c R g hR hT hgc hc hunit
  have he : EqOn (fun w => g w*(resolventDerivative D B 0 w).trace)
      (fun w => ∑ i, (W*B*V) i i*(g w/(w-z i)^2)) (sphere c R) := by
    intro w hw
    dsimp only
    rw [resolventDerivative_diag D B V W z w hWV hD (fun i=>sub_pole_ne (hne i) hw),Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by ring
  convert h using 1
  rw [circleIntegral.integral_congr hR.le he, circleIntegral.integral_fun_sum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [show (fun w => (W*B*V) i i * (g w/(w-z i)^2)) =
      (fun w => (W*B*V) i i • (g w/(w-z i)^2)) from rfl, circleIntegral.integral_smul]
    have hC := cauchy_double hR hg (hne i)
    simp only [smul_eq_mul] at *
    rw [mul_left_comm,hC]
    split_ifs <;> simp
  · intro i _
    exact (((hg.continuousOn.mono sphere_subset_closedBall).div
      ((continuous_id.sub continuous_const).pow 2).continuousOn
      (fun w hw=>pow_ne_zero _ (sub_pole_ne (hne i) hw))).const_mul _).circleIntegrable hR.le

end
end PPT.Concrete

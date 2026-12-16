
import PPT.Concrete.SpectralTilt
import PPT.Concrete.OrdinaryAdapter
import PPT.DeterminantWeighted

/-! The normalized pencil satisfies the complete measured tail inequality. -/
namespace PPT.Concrete

open scoped BigOperators Polynomial
open Matrix PPT.Inertia PPT.Bridge.Exchange
noncomputable section

variable {n : ℕ}

namespace NormalizedPencil

theorem leading_charpoly (P : NormalizedPencil n) :
    (P.Y 0).charpoly=∏ i,(Polynomial.X-Polynomial.C (P.z i)) :=
  spectrum_of_conjugate _ _ _ _ P.invertibleV P.invertibleW P.conjugate

theorem leading_disk (P : NormalizedPencil n) (i : Fin n) : Complex.normSq (P.z i) ≤ 1 := by
  have hh := (cone_complex_iff _).1 (unit_disk P.Y P.disk 0 (P.z i) (P.eigen i))
  have hp := hh.2
  rw [Complex.sub_re,Complex.one_re,square_complex,Complex.ofReal_re] at hp
  linarith

theorem spectral_defect_eq (P : NormalizedPencil n) :
    defectMass (List.ofFn P.z) = PPT.Inertia.defect complexCoordinates (P.Y 0) := by
  change defectMass (List.ofFn P.z) = (n:ℝ)-(PPT.Inertia.traceSq (P.Y 0)).re
  rw [defect_list_sq,P.traceSq]
  rw [sigma_sum]

def inverseCircleTilt (P : NormalizedPencil n) (t : ℝ) :=
  inverseTilt n (circleMatrix (P.Y 0) t) (circleTilt (P.Y 0) t)

theorem inverseCircleTilt_continuous (P : NormalizedPencil n) (hd : 6 ≤ n) :
    Continuous P.inverseCircleTilt :=
  inverseTilt_continuous (by omega) _ _ P.leading_charpoly (P.eigen_re_ne_zero hd)

theorem inverseCircleTilt_pos (P : NormalizedPencil n) (hd : 6 ≤ n) (t : ℝ) :
    0 < P.inverseCircleTilt t := by
  unfold inverseCircleTilt inverseTilt
  exact div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr
    (circle_det_nonzero _ _ P.leading_charpoly (P.eigen_re_ne_zero hd) t))

theorem inverseCircleTilt_moments (P : NormalizedPencil n) (hd : 6 ≤ n) :
    avgReal P.inverseCircleTilt ≤ 1/Real.sqrt (P.balanced hd).α ∧
    avgReal (fun t => P.inverseCircleTilt t^2) ≤ (rootMoment (P.balanced hd).α)^2 := by
  let H := P.balanced hd
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  have he : H.α=1-δ := rfl
  have hm := inverseTilt_moments (by omega : 0<n) (P.Y 0) P.z P.leading_charpoly P.leading_disk
    (P.eigen_re_ne_zero hd) P.spectral_defect_eq (P.defect_lt_one hd)
  refine ⟨?_,?_⟩
  · rw [he]
    exact hm.1
  · have hx : 0 < Real.sqrt H.α := Real.sqrt_pos.mpr (P.alpha_pos hd)
    have hsq : (Real.sqrt H.α)^2=H.α := Real.sq_sqrt (P.alpha_pos hd).le
    have hα := P.alpha_pos hd
    change 0<H.α at hα
    have hh : (rootMoment H.α)^2 = (2-δ)/(2*(Real.sqrt H.α)^3) := by
      change (Real.sqrt ((1+H.α)/(2*H.α*Real.sqrt H.α)))^2 = _
      rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
      have hδa : 1+H.α = 2-δ := by rw [he]; ring
      have hh₁ : 2*H.α*Real.sqrt H.α=2*(Real.sqrt H.α)^3 := by
        linear_combination (-2*Real.sqrt H.α)*hsq
      rw [hδa,hh₁]
    rw [hh,he]
    exact hm.2

theorem tailPencil_ne_zero {m : ℕ} {i : Fin (m+1)} (hi : i ∈ tailPencil m) : i ≠ 0 := by
  obtain ⟨j,hj,hij⟩ := List.mem_map.mp hi
  rw [← hij]
  exact Fin.succ_ne_zero _

theorem normalized_tail (P : NormalizedPencil n) (hd : 6 ≤ n) : (P.balanced hd).TailBound := by
  let H := P.balanced hd
  let S := P.inverseCircleTilt
  let f := fun t => (S t:ℂ)
  have hc : Continuous S := P.inverseCircleTilt_continuous hd
  have hf : Continuous f := Complex.continuous_ofReal.comp hc
  have hmean : ordinaryAngles.toTestMean.Pointwise complexCoordinates.toReadout :=
    ordinary_pointwise
  have ha := H.angular_test ordinaryAngles hd (fun t i => rfl)
  have hm : H.coord.re (H.E.eval (fun t => PPT.Trace.sq (f t))) ≤ (rootMoment H.α)^2 := by
    change (ordinaryAverage.eval (fun t => PPT.Trace.sq (f t))).re ≤ _
    have hsq (t : ℝ) : PPT.Trace.sq (f t)=(S t^2:ℝ) := by
      rw [square_complex]
      change (Complex.normSq (S t:ℂ):ℂ) = _
      rw [Complex.normSq_ofReal,pow_two]
    rw [funext hsq, ordinary_average_real (f:=fun t => S t^2) (hc.pow 2),Complex.ofReal_re]
    exact (P.inverseCircleTilt_moments hd).2
  apply H.tailBound_of_pointwise hd ordinaryAngles.toTestMean hmean ha f hf hm
  intro i hi j hj t
  let R := P.resolventNative hd t
  have hM := circle_det_nonzero (P.Y 0) P.z P.leading_charpoly (P.eigen_re_ne_zero hd) t
  have hR : circleMatrix (P.Y 0) t*R=1 := P.resolvent_right_inverse hd t
  have ht := circle_tail_pair P.Y P.disk (show 0<n by omega) t R hR hM i j
    (tailPencil_ne_zero hi) (tailPencil_ne_zero hj)
  change ‖resolventTracePair R (P.Y i) (P.Y j)‖ ≤ Real.exp 1*(n:ℝ)*S t at ht
  have hcoupl : H.coord.re (coupling (H.unweighted t i) (H.unweighted t j)) =
      ‖resolventTracePair R (P.Y i) (P.Y j)‖^2 := by
    change (coupling (PPT.Trace.mul (PPT.Frame.fin n) (P.Y i) R)
      (PPT.Trace.mul (PPT.Frame.fin n) (P.Y j) R)).re = _
    unfold coupling traceMass
    simp only [mul_fin,tr_fin,square_complex,Complex.ofReal_re,← Complex.sq_norm]
    unfold resolventTracePair
    have ht₁ : (P.Y i*R*(P.Y j*R)).trace = ((P.Y i*R*P.Y j)*R).trace := by
      simp only [Matrix.mul_assoc]
    have ht₂ : (R*(P.Y i*R*P.Y j)).trace = (R*P.Y i*(R*P.Y j)).trace := by
      simp only [Matrix.mul_assoc]
    rw [ht₁,Matrix.trace_mul_comm (P.Y i*R*P.Y j) R,ht₂]
  rw [hcoupl]
  have hs : H.coord.re (PPT.Trace.sq (f t)) = S t^2 := by
    change (PPT.Trace.sq (f t)).re = _
    rw [square_complex,Complex.ofReal_re]
    change Complex.normSq (S t:ℂ) = _
    rw [Complex.normSq_ofReal,pow_two]
  rw [hs]
  calc
    _ ≤ 100*(Real.exp 1*(n:ℝ)*S t)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by norm_num)
    _ = (100*Real.exp 1^2)*((n:ℝ)^2*S t^2) := by ring
    _ ≤ 739*((n:ℝ)^2*S t^2) := mul_le_mul_of_nonneg_right
      (show 100*Real.exp 1^2≤739 by linarith [e_squared])
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

end NormalizedPencil
end
end PPT.Concrete


import PPT.Concrete.FiveGain
import PPT.Concrete.HeadMatrix

/-! Exact centering of the two measured head costs in dimension five. -/
namespace PPT.Concrete.FiveParameters

open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Bridge.ResolventCount PPT.Singular PPT.Analytic PPT.Trace TestMean
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

variable {P : NormalizedPencil 5} (S : FiveParameters P)

theorem centered_derivative5 :
    let H := S.balanced
    H.derivative S.angleTurn = (1/5:ℝ)^2 *
      (PPT.Inertia.TestMean.mass H.E (fun t => ∑ i, ordinaryAngles.centered (H.z i) t)).re := by
  let H := S.balanced
  let Z := S.angleTurn
  let A := ordinaryAngles
  let f := fun t => traceSq (Z t)
  have he (t : ℝ) : f t = ∑ i, H.rotatedValue cosAngle sinAngle t i * H.rotatedValue cosAngle sinAngle t i := by
    have hh : f t = PPT.total (List.finRange 5) (fun i =>
      H.rotatedValue cosAngle sinAngle t i * H.rotatedValue cosAngle sinAngle t i) :=
      response_matrix H.V H.W H.inverse _ _
    rwa [total_fin_C] at hh
  have hmean : H.E.eval f = (5:ℂ) := by
    rw [funext he,average_fin_add]
    have hm (i : Fin 5) : H.E.eval (fun t => H.rotatedValue cosAngle sinAngle t i*
      H.rotatedValue cosAngle sinAngle t i) = 1 := S.angle_moments.2 i
    simp [hm]
  have hf : A.regular f := A.toTestMean.trace (A.toTestMean.product S.rotated_test S.rotated_test)
  have hvar := avg_variance H.E A.unital f (A.star hf)
  rw [hmean] at hvar
  have hsq : (PPT.Trace.sq (5:ℂ)).re = 25 := by
    rw [square_complex,Complex.ofReal_re, Complex.normSq_apply]
    norm_num
  have hv := congrArg Complex.re hvar
  rw [Complex.sub_re,hsq] at hv
  have hPoint (t : ℝ) : f t-(5:ℂ) = ∑ i, A.centered (H.z i) t := by
    have hh := H.angular_mode_sum A (fun _ _ => rfl) t
    change f t-((5:Nat):ℂ) = _ at hh
    rwa [total_fin_C,show ((5:Nat):ℂ) = 5 by norm_num] at hh
  have hp : (fun t => PPT.Trace.sq (f t-5)) = (fun t => PPT.Trace.sq
    (∑ i, A.centered (H.z i) t)) := funext (fun t => congrArg PPT.Trace.sq (hPoint t))
  rw [hp] at hv
  change _ = (1/5:ℝ)^2 * (PPT.Inertia.TestMean.mass H.E (fun t => ∑ i, A.centered (H.z i) t)).re
  change (1/5:ℝ)^2*(PPT.Inertia.TestMean.mass H.E f).re-1 = _
  unfold PPT.Inertia.TestMean.mass
  rw [hv]
  ring

theorem excess_trace5 :
    S.balanced.T = mean S.balanced.coord.toReadout S.balanced.E 5
      (fun t => traceMass (S.angleTurn t)) := by
  let H := S.balanced
  let Z := S.angleTurn
  have hm : mean H.coord.toReadout H.E 5 (fun _ => ((5:Nat):ℂ)*((5:Nat):ℂ)) = 1 := by
    change (1/(5:ℝ))^2 * Complex.re (H.E.eval (fun _ => ((5:Nat):ℂ)*((5:Nat):ℂ))) = 1
    rw [avg_const _ H.positivity.unital]
    norm_num [Complex.mul_re]
  have eq := congrArg (mean H.coord.toReadout H.E 5) (funext (fun t => (S.rotation t).trace))
  change mean _ _ _ (fun t => traceMass (H.A t)+traceMass (H.B t)) =
    mean _ _ _ (fun t => ((5:Nat):ℂ)*((5:Nat):ℂ)+traceMass (Z t)) at eq
  rw [mean_add,mean_add,H.head_a,H.head_b,hm] at eq
  change H.b+H.c-1 = _
  linarith

theorem centered_trace5 :
    let H := S.balanced
    H.T-H.J = (1/5:ℝ)^2 *
      (PPT.Inertia.TestMean.mass H.E (fun t => ∑ i, (ordinaryAngles.rot (H.z i) t-eps (H.side i)))).re := by
  let H := S.balanced
  let A := ordinaryAngles
  let f := fun t => tr (PPT.Frame.fin 5) (S.angleTurn t)
  have he : H.E.eval f = ∑ i, eps (H.side i) := by
    unfold f
    simp only [show S.angleTurn = H.turn A.c A.q from rfl,angle_trace_sum H A (fun _ _ => rfl),average_fin_add]
    apply Finset.sum_congr rfl
    intro i _
    exact (A.scalar_moments H.coord realArch (S.signed_side i)).1
  have hf : A.regular f := A.toTestMean.trace S.rotated_test
  have hvar := avg_variance H.E A.unital f (A.star hf)
  have hvar' : PPT.Inertia.TestMean.mass H.E (fun t => ∑ i, (A.rot (H.z i) t-eps (H.side i))) =
      PPT.Inertia.TestMean.mass H.E f - PPT.Trace.sq (H.E.eval f) := by
    have hh (t) : (∑ i, (A.rot (H.z i) t-eps (H.side i))) = f t - H.E.eval f := by
      unfold f
      rw [Finset.sum_sub_distrib,he]
      exact congrArg (fun x : ℂ => x-(∑ i, eps (H.side i))) (angle_trace_sum H A (fun _ _ => rfl) t).symm
    simpa only [hh,PPT.Inertia.TestMean.mass] using hvar
  change H.T-H.J = (1/5:ℝ)^2 * (PPT.Inertia.TestMean.mass H.E (fun t => ∑ i, (A.rot (H.z i) t-eps (H.side i)))).re
  rw [show H.T = _ from S.excess_trace5,BalancedInput.J,hvar',he,sign_sum_cast]
  have hc' : PPT.Trace.sq ((plusCount H.side:ℂ)-(minusCount H.side:ℂ)) =
      (((plusCount H.side:ℝ)-(minusCount H.side:ℝ))^2:ℝ) := by
    rw [show (plusCount H.side:ℂ)-(minusCount H.side:ℂ) =
      (((plusCount H.side:ℝ)-(minusCount H.side:ℝ)):ℝ) by norm_cast,square_complex]
    congr 1
    rw [Complex.normSq_ofReal,pow_two]
  change ((1/5:ℝ)^2)*(PPT.Inertia.TestMean.mass H.E f).re - _ =
    (1/5:ℝ)^2*(PPT.Inertia.TestMean.mass H.E f - PPT.Trace.sq ((plusCount H.side:ℂ)-(minusCount H.side:ℂ))).re
  rw [hc',Complex.sub_re,Complex.ofReal_re]
  ring

theorem centered_head_energy5 (a : ℝ) :
    let H := S.balanced
    H.derivative S.angleTurn - a*(H.T-H.J) =
      (1/5:ℝ)^2 * bothEnergy ordinaryAngles complexCoordinates.toReadout
        (firstSum ordinaryAngles S.signed_side) (secondSum ordinaryAngles S.signed_side) a 0 := by
  let H := S.balanced
  let A := ordinaryAngles
  change H.derivative S.angleTurn-a*(H.T-H.J) = _
  rw [S.centered_derivative5,S.centered_trace5]
  change _ = (1/5:ℝ)^2 * ((PPT.Inertia.TestMean.mass H.E (bothEven A (secondSum A S.signed_side) 0)).re -
    a*(PPT.Inertia.TestMean.mass H.E (bothEven A (firstSum A S.signed_side) 0)).re)
  rw [show bothEven A (firstSum A S.signed_side) 0 =
      (fun t => ∑ i, (A.rot (H.z i) t-eps (H.side i))) from funext (firstSignal A S.signed_side),
    show bothEven A (secondSum A S.signed_side) 0 =
      (fun t => ∑ i, A.centered (H.z i) t) from funext (secondSignal A S.signed_side)]
  change (1/5:ℝ)^2*(PPT.Inertia.TestMean.mass H.E (fun t => ∑ i, A.centered (H.z i) t)).re -
    a*((1/5:ℝ)^2*(PPT.Inertia.TestMean.mass H.E (fun t=>∑ i, (A.rot (H.z i) t-eps (H.side i)))).re) = _
  ring

end
end PPT.Concrete.FiveParameters


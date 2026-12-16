import PPT.Concrete.FiveAngular

/-! Exact energy rotation and pressure accounting for the five-dimensional branch. -/
namespace PPT.Concrete.FiveParameters

open Matrix
open PPT.Trace (mul density)
open PPT.Singular (eye)
open PPT.Inertia (Angles BalancedInput similar similar_linear similar_one mean mean_add mean_sub mean_two
  energyScore traceMass coupling mixedRow tailPencil weightedTail wholePencil avg_const rotated_energy)
open scoped ComplexOrder ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1500000

variable {P : NormalizedPencil 5} (S : FiveParameters P)

theorem angular_test : ordinaryAngles.toTestMean.MatrixTest S.balanced.A := by
  let H := S.balanced
  change ordinaryAngles.toTestMean.MatrixTest H.A
  rw [funext H.common]
  exact ordinaryAngles.toTestMean.diagonalized H.V H.W H.r
    (fun i => ordinaryAngles.regular_res H.coord (S.signed_side i))

theorem positive_costs : S.balanced.PositiveCosts :=
  ordinaryAngles.toTestMean.costs S.angular_test

abbrev angleTurn := S.balanced.turn cosAngle sinAngle

theorem rotation : S.balanced.Rotation S.angleTurn := by
  let H := S.balanced
  intro t
  refine ⟨cosAngle t,sinAngle t,cosAngle_conj t,sinAngle_conj t,real_circle t,?_,?_⟩
  · rw [H.similar_b,show H.A t = similar H.V H.W (H.r t) from H.common t,similar_linear,
      ← similar_one _ _ H.inverse]
    apply congrArg (similar H.V H.W)
    funext i
    have hh := S.resolved t i
    change cosAngle t * H.r t i + sinAngle t * (H.z i * H.r t i) = 1
    change (cosAngle t+sinAngle t*H.z i)*H.r t i = 1 at hh
    linear_combination hh
  · rw [H.similar_b,show H.A t = similar H.V H.W (H.r t) from H.common t,similar_linear]
    apply congrArg (similar H.V H.W)
    funext i
    unfold BalancedInput.rotatedValue
    ring

private theorem mean_one5 :
    mean S.balanced.coord.toReadout S.balanced.E 5 (fun _ => ((5:Nat):ℂ)*((5:Nat):ℂ)) = 1 := by
  let H := S.balanced
  change (1/(5:ℝ))^2 * Complex.re (H.E.eval (fun _ => ((5:Nat):ℂ)*((5:Nat):ℂ))) = 1
  rw [avg_const _ H.positivity.unital]
  norm_num [Complex.mul_re]

theorem energy_identity :
    let H := S.balanced
    let Z := S.angleTurn
    H.U + (2*H.β-H.β^2)*H.gain Z + H.β^2*H.costAB + 2*H.β*H.costTail =
      2 + 2*H.T + H.derivative Z + 2*H.tail + 2*H.mixed Z + H.rest := by
  let H := S.balanced
  let Z := S.angleTurn
  let w : ℂ := PPT.Trace.sq (H.amp 0)
  let s := tailPencil P.m
  have hp (t : ℝ) : energyScore (PPT.Frame.fin (P.m+1)).opt.items (wholePencil H.amp H.Y) (H.A t) +
      (1-w*w)*(traceMass (H.B t) + coupling (Z t) (H.B t)) +
      (1-w)*((1-w)*coupling (H.A t) (H.B t)) +
      2*((1-w)*mixedRow s (H.X t) (H.B t)) =
      2*(traceMass (H.A t)+traceMass (H.B t)) +
      (coupling (Z t) (Z t)-((5:Nat):ℂ)*((5:Nat):ℂ)) +
      2*(PPT.Inertia.traceScore s (weightedTail H.amp H.Y) (H.A t) + mixedRow s (H.X t) (Z t)) +
      energyScore s (weightedTail H.amp H.Y) (H.A t) := by
    rw [← mul_assoc (1-w),← mul_assoc (2:ℂ)]
    exact rotated_energy H.amp H.Y (H.A t) (Z t) (S.rotation t)
  have he := congrArg (mean H.coord.toReadout H.E 5) (funext hp)
  unfold w at he
  have hm : mean H.coord.toReadout H.E 5 (fun _ => ((5:Nat):ℂ)*((5:Nat):ℂ)) = 1 := S.mean_one5
  simp only [mean_add,mean_two,mean_sub,H.mean_gain,H.mean_beta,H.head_a,H.head_b] at he
  rw [hm] at he
  change H.U + (2*H.β-H.β^2)*(_+_) + H.β*(H.β*H.costAB) + 2*(H.β*H.costTail) =
    2*(H.b+H.c) + H.derivative Z + 2*(H.tail+H.mixed Z) + H.rest at he
  change H.U + (2*H.β-H.β^2)*H.gain Z + H.β^2*H.costAB + 2*H.β*H.costTail =
      2 + 2*H.T + H.derivative Z + 2*H.tail + 2*H.mixed Z + H.rest
  unfold BalancedInput.gain
  rw [mean_add,H.head_b]
  have ht : H.T = H.b+H.c-1 := rfl
  nlinarith

theorem pressure_tangent5 {β T Q p U : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1/4) (hT : (1/25:ℝ) ≤ T) (hQ : 0 ≤ Q)
    (hs : PPT.Analytic.Spectrum (1/5:ℝ) β (1/25:ℝ) T Q p U) :
    PPT.Five.pressure5 β + 52/25 + (PPT.Five.weight5 β + 2)*(T-1/25) + 5*Q ≤ U := by
  have htan := PPT.Analytic.tangent_pressure hβ (by linarith) (by norm_num) hT hQ hs
  have ha : (36/25:ℝ)*(PPT.Five.weight5 β+2) ≤ 2*(2-β)^2*(26/25) := by
    have hw : PPT.Five.weight5 β ≤ 8*(1-β/2)*(1-β/2)*26/36-2 := by
      unfold PPT.Five.weight5 PPT.Finite.smaller
      split <;> linarith
    nlinarith
  have hq : (36/25:ℝ)*5 ≤ 4*(2-β)*(26/25) := by linarith
  have hA := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hT)
  have hQ' := mul_le_mul_of_nonneg_right hq hQ
  have hc : (36/25:ℝ)*(PPT.Five.pressure5 β + 52/25) = (2-β)^2*(26/25)^2 := by
    unfold PPT.Five.pressure5
    ring
  have hsum : (36/25:ℝ)*(PPT.Five.pressure5 β + 52/25 + (PPT.Five.weight5 β + 2)*(T-1/25) + 5*Q) ≤
      (36/25:ℝ)*U := by
    rw [mul_add,mul_add,hc]
    rw [← mul_assoc (36/25:ℝ),← mul_assoc (36/25:ℝ)]
    norm_num at htan ⊢
    linarith
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 36/25)).mp hsum

private theorem controls_reindex_beta {v : Nat} (h : v=1) (s : PPT.Five.Controls ℝ v) :
    (h ▸ s : PPT.Five.Controls ℝ 1).β = s.β := by cases h; rfl

private theorem controls_reindex_delta {v : Nat} (h : v=1) (s : PPT.Five.Controls ℝ v) :
    (h ▸ s : PPT.Five.Controls ℝ 1).δ = s.δ := by cases h; rfl

/-- Pressure available to the first-disk and determinant tests. Only actual
energy measurements enter the three separately proved analytic bounds. -/
theorem room_bound (hv : S.v = 1) (z : ℝ)
    (hhead : S.balanced.derivative S.angleTurn ≤ z+
      PPT.Five.weight5 S.controls.β*(S.balanced.T-S.balanced.J))
    (htail : S.balanced.rest ≤ PPT.Five.tail5 S.controls.β
      (PPT.Finite.moment (1-S.controls.δ) (PPT.Finite.Roots.root (1-S.controls.δ))))
    (hgain : PPT.Five.gain5 S.controls.β (PPT.Finite.Roots.root (1-S.controls.δ)) ≤
      (2*S.balanced.β-S.balanced.β^2)*S.balanced.gain S.angleTurn) :
    PPT.Five.room5 (hv ▸ S.controls) z ≤ 2*(S.balanced.mixed S.angleTurn-(3/2)*S.balanced.tail) := by
  let H := S.balanced
  have hJ : H.J=(1/25:ℝ) := by
    change S.balanced.J = _
    rw [S.J_eq,hv]
    norm_num
  have hs := S.spectrum
  obtain ⟨hT,hQ,_⟩ := S.first_angular_data
  change H.J ≤ H.T at hT
  rw [hJ] at hT
  change PPT.Analytic.Spectrum (1/5:ℝ) H.β H.J H.T H.tail H.P H.U at hs
  rw [hJ] at hs
  have hb : H.β = S.controls.β := S.balanced_beta
  rw [hb] at hs
  have hp := pressure_tangent5 S.controls.beta.1 S.controls.beta.2 hT hQ hs
  have he := S.energy_identity
  have hn := H.cost_nonnegative S.positive_costs
  have hβ : 0 ≤ H.β := hb.symm ▸ S.controls.beta.1
  have ha := mul_nonneg (sq_nonneg H.β) hn.1
  have hc := mul_nonneg (show 0≤2*H.β by linarith) hn.2
  unfold PPT.Five.room5
  rw [controls_reindex_beta,controls_reindex_delta]
  change H.derivative S.angleTurn ≤ z+PPT.Five.weight5 S.controls.β*(H.T-H.J) at hhead
  rw [hJ] at hhead
  linarith

end
end PPT.Concrete.FiveParameters


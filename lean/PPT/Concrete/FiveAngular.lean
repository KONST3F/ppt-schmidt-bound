import PPT.Concrete.FiveControls

/-! The exact ordinary angular pencil and pressure model in dimension five. -/
namespace PPT.Concrete.FiveParameters

open Matrix
open PPT.Trace (mul density)
open PPT.Singular (eye)
open PPT.Inertia (BalancedInput positiveSide similar real_response_balance response_order excess
  trace_decomposition tail_positive balanced_symmetry)
open PPT.Inertia (Angles)
open scoped ComplexOrder ComplexConjugate BigOperators
noncomputable section

variable {P : NormalizedPencil 5} (S : FiveParameters P)

include S in
theorem signed_side (i : Fin 5) : Angles.Side complexCoordinates
    (positiveSide (complexCoordinates.re (P.z i))) (P.z i) := by
  change (if positiveSide ((P.z i).re) then 0 < (P.z i).re else (P.z i).re < 0)
  unfold positiveSide
  simp only [decide_eq_true_eq]
  by_cases h : 0 < (P.z i).re
  · simp [h]
  · simp only [ite_eq_right h]
    exact lt_of_le_of_ne (le_of_not_gt h) (S.re_ne_zero i)

def balanced : BalancedInput ℂ ℝ ℝ 5 P.m :=
  let L := complexCoordinates
  let A := ordinaryAngles
  let e := fun i => positiveSide (L.re (P.z i))
  have hsides : ∀ i, Angles.Side L (e i) (P.z i) := S.signed_side
  let r := fun t i => A.res (P.z i) t
  let X := fun t => similar P.V P.W (r t)
  have ht : A.toTestMean.MatrixTest X :=
    A.toTestMean.diagonalized P.V P.W r (fun i => A.regular_res L (hsides i))
  ⟨L,complex_eigenvalue_exists,P.a,P.Y,P.ppt,P.disk,P.maxWeight,P.weight_one,P.phase,P.real,
    P.V,P.W,ordinaryAverage,X,r,A.toTestMean.moments ht,
    fun _ => rfl,P.z,
    (by rw [mul_fin,eye_fin]; exact P.invertibleW),
    (P.conjugate.trans (similar_std _ _ _).symm),
    fun i j => A.cleared_exchange L realArch (hsides i) (hsides j),
    fun i j => A.opposite_zero L realArch (hsides i) (hsides j)⟩

theorem balanced_beta : S.balanced.β = S.controls.β := S.beta_eq.symm
theorem balanced_alpha : S.balanced.α = 1-S.controls.δ := by rw [S.delta_eq]; rfl

theorem resolved (t : ℝ) (i : Fin 5) :
    (cosAngle t+sinAngle t*P.z i)*S.balanced.r t i = 1 := by
  have hn := PPT.Inertia.angular_nonzero complexCoordinates (cosAngle t) (sinAngle t) (P.z i)
    (cosAngle_conj t) (sinAngle_conj t) (real_circle t) (S.re_ne_zero i)
  exact mul_inv_cancel₀ hn

def resolvent (t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ := S.balanced.A t
def turn (t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ := S.balanced.turn cosAngle sinAngle t

theorem resolvent_diagonal (t : ℝ) :
    S.resolvent t = P.V*Matrix.diagonal (S.balanced.r t)*P.W :=
  (S.balanced.common t).trans (similar_std _ _ _)

theorem resolvent_is_inverse (t : ℝ) :
    S.resolvent t = (cosAngle t • (1 : Matrix (Fin 5) (Fin 5) ℂ) + sinAngle t • P.Y 0)⁻¹ := by
  let M := cosAngle t • (1 : Matrix (Fin 5) (Fin 5) ℂ) + sinAngle t • P.Y 0
  let l := fun i => cosAngle t + sinAngle t * P.z i
  have hdg : Matrix.diagonal l * Matrix.diagonal (S.balanced.r t) = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i => l i * S.balanced.r t i) = fun _ => 1 from funext (S.resolved t),Matrix.diagonal_one]
  have hr : M*S.resolvent t = 1 := by
    change (cosAngle t • (1 : Matrix (Fin 5) (Fin 5) ℂ)+sinAngle t • P.Y 0)*S.resolvent t=1
    rw [P.pencil_diagonal,S.resolvent_diagonal]
    change (P.V * Matrix.diagonal l * P.W) * (P.V * Matrix.diagonal (S.balanced.r t) * P.W) = 1
    calc
      _ = (P.V * Matrix.diagonal l) * (P.W * P.V) * Matrix.diagonal (S.balanced.r t) * P.W := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [P.invertibleW,Matrix.mul_one,Matrix.mul_assoc P.V,hdg,Matrix.mul_one,P.invertibleV]
  have hv : IsUnit M.det := by
    have hh := congrArg Matrix.det hr
    rw [Matrix.det_mul,Matrix.det_one] at hh
    exact .of_mul_eq_one _ hh
  change _ = M⁻¹
  calc
    _ = (M⁻¹*M)*S.resolvent t := by rw [Matrix.nonsing_inv_mul M hv,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,hr,Matrix.mul_one]

theorem turn_eq (t : ℝ) :
    S.turn t = (sinAngle t • (1 : Matrix (Fin 5) (Fin 5) ℂ) + cosAngle t • P.Y 0) * S.resolvent t := by
  let H := S.balanced
  have he : H.A t = similar H.V H.W (H.r t) := H.common t
  have h : H.turn cosAngle sinAngle t =
      PPT.Inertia.add (PPT.Inertia.smul (sinAngle t) (H.A t)) (PPT.Inertia.smul (cosAngle t) (H.B t)) := by
    rw [H.similar_b,he,PPT.Inertia.similar_linear]
    unfold BalancedInput.turn BalancedInput.rotatedValue
    congr 1
    funext i
    ring
  let R : Matrix (Fin 5) (Fin 5) ℂ := H.A t
  let B : Matrix (Fin 5) (Fin 5) ℂ := H.B t
  have hb : B = P.Y 0 * R := mul_fin _ _
  calc
    _ = sinAngle t • R + cosAngle t • B := h
    _ = _ := by
      change sinAngle t • R + cosAngle t • B = (sinAngle t • 1 + cosAngle t • P.Y 0) * R
      rw [hb,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]

theorem imbalance_square :
    ((PPT.Bridge.ResolventCount.plusCount S.balanced.side:ℝ)-(PPT.Bridge.ResolventCount.minusCount S.balanced.side:ℝ))^2 = (S.v:ℝ)^2 :=
  PPT.Inertia.squared_imbalance _ S.balanced.side S.v S.signed_side S.signed.2.1

theorem J_eq : S.balanced.J = (S.v:ℝ)^2/25 := by
  unfold BalancedInput.J
  rw [S.imbalance_square]
  norm_num
  ring

theorem first_angular_data :
    let H := S.balanced
    H.J ≤ H.T ∧ 0 ≤ H.tail ∧ H.b+H.c = 1+H.T ∧ H.c ≤ H.b ∧
      H.P = H.b+(1-H.β)*H.c+H.tail := by
  let H := S.balanced
  let L := complexCoordinates
  have hp := real_response_balance L H.E H.V H.W H.A H.r H.positivity H.inverse H.common H.side H.z H.cleared H.cancel
  have hJ : H.J ≤ H.T := by
    unfold BalancedInput.J BalancedInput.T excess PPT.Inertia.headTrace
    change ((PPT.Bridge.ResolventCount.plusCount H.side:ℝ)-(PPT.Bridge.ResolventCount.minusCount H.side:ℝ))^2*
      (1/5:ℝ)^2 ≤ (1/5:ℝ)^2*L.re (PPT.Inertia.response H.E H.r (fun _ => 1))+
      (1/5:ℝ)^2*L.re (PPT.Inertia.response H.E H.r H.z)-1
    norm_num at hp ⊢
    linarith
  have hside : ∀ i, if H.side i then 0 < L.re (H.z i) else L.re (H.z i) < 0 := S.signed_side
  have hspec : ∀ i, PPT.Hermitian.cone (1-PPT.Trace.sq (H.z i)) :=
    fun i => PPT.Inertia.unit_disk P.Y P.disk 0 (P.z i) (P.eigen i)
  have horder := response_order L H.E H.r H.side H.z hside hspec H.cleared H.cancel
  refine ⟨hJ,tail_positive _ _ _ _ _ H.positivity,?_,mul_le_mul_of_nonneg_left horder (sq_nonneg _),?_⟩
  · unfold BalancedInput.T excess BalancedInput.b BalancedInput.c
    ring
  · unfold BalancedInput.P
    rw [trace_decomposition H.coord.toReadout H.amp H.Y H.E H.V H.W H.A H.r H.z H.inverse H.leading H.common]
    unfold BalancedInput.b BalancedInput.c BalancedInput.β BalancedInput.tail
    ring

theorem spectrum :
    let H := S.balanced
    PPT.Analytic.Spectrum (1/5:ℝ) H.β H.J H.T H.tail H.P H.U := by
  let H := S.balanced
  have hs : ∀ i, if H.side i then 0 < H.coord.re (H.z i) else H.coord.re (H.z i) < 0 := S.signed_side
  have hc := balanced_symmetry H.coord H.side H.z (PPT.Bridge.Exchange.coefficient H.E H.r) hs H.cleared H.cancel
  obtain ⟨_,_,hbc,hle,htr⟩ := S.first_angular_data
  exact PPT.Inertia.pressure_list H.coord.toReadout H.E H.V H.W H.A H.r H.side (by decide)
    H.positivity H.common hc H.cancel _ _ H.ppt (by norm_num) rfl hbc hle htr

end
end PPT.Concrete.FiveParameters


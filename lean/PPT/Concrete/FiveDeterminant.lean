
import PPT.Concrete.CircleMixed
import PPT.Concrete.NormalizedMixed
import PPT.Concrete.FiveAngular
import PPT.Five.DeterminantTransfer

/-! Exact ordinary determinant and tail estimates at dimension five. -/
namespace PPT.Concrete.FiveParameters

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia
noncomputable section
set_option maxHeartbeats 1500000

variable {P : NormalizedPencil 5} (S : FiveParameters P)

theorem circleR5_continuous : Continuous S.resolvent := by
  have ht := ordinaryAngles.toTestMean.diagonalized P.V P.W S.balanced.r
    (fun i => ordinaryAngles.regular_res complexCoordinates (S.signed_side i))
  have h (t : ℝ) : S.resolvent t = similar P.V P.W (S.balanced.r t) := S.balanced.common t
  rw [funext h]
  exact continuous_pi (fun i => continuous_pi (fun j => ht i j))

include S in
theorem alpha5_pos : 0<1-PPT.Inertia.defect complexCoordinates (P.Y 0) := by
  change 0<1-P.δ5
  rw [← S.delta_eq]
  linarith [S.controls.delta.2]

theorem trace_turn5 (t : ℝ) : (S.resolvent t*turningMatrix (P.Y 0) t).trace =
    ∑ i, scalarTurn (Real.cos t) (Real.sin t) (P.z i) := by
  let z := fun i : Fin 5 => scalarTurn (Real.cos t) (Real.sin t) (P.z i)
  have he : S.turn t = P.V*Matrix.diagonal z*P.W := by
    change similar P.V P.W (S.balanced.rotatedValue cosAngle sinAngle t) = _
    rw [similar_std]
    rfl
  change _ = ∑ i,z i
  rw [Matrix.trace_mul_comm,show turningMatrix (P.Y 0) t*S.resolvent t=S.turn t from
    (S.turn_eq t).symm,he,Matrix.trace_mul_comm (P.V*Matrix.diagonal z) P.W,
    ← Matrix.mul_assoc,P.invertibleW,Matrix.one_mul,Matrix.trace_diagonal]

theorem r5_eq : P.r5=|P.meanLeading.im| := P.leading_tilt_magnitude

include S in
theorem circleR5_radius : |P.meanLeading.im|≤31/100 := by
  rw [← (r5_eq (P:=P))]
  have hr : 0≤P.r5 := by rw [(r5_eq (P:=P))]; exact abs_nonneg _
  apply (sq_le_sq₀ hr (by norm_num : (0:ℝ)≤31/100)).mp
  have hh := S.radius_spectral
  have hδ := S.controls.delta.2
  linarith

def circleContext : CircleContext P where
  dim := by decide
  alpha_pos := S.alpha5_pos
  nonzero_re := S.re_ne_zero
  R := S.resolvent
  continuousR := S.circleR5_continuous
  right_inv := by
    intro t
    have h : S.resolvent t=(circleMatrix (P.Y 0) t)⁻¹ := S.resolvent_is_inverse t
    rw [h]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (circle_det_nonzero (P.Y 0) P.z P.leading_charpoly S.re_ne_zero t))
  traceRot := S.trace_turn5
  radius := S.circleR5_radius


private theorem coupling_native_cycle {n : ℕ} (R U V : CMat n) :
    coupling (U*R) (V*R) = (Complex.normSq (resolventTracePair R U V):ℂ) := by
  have ht : ((U*R)*(V*R)).trace=((R*U)*(R*V)).trace := by
    calc
      _ = ((U*R*V)*R).trace := by simp only [Matrix.mul_assoc]
      _ = (R*(U*R*V)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  change PPT.Trace.sq (PPT.Trace.tr (PPT.Frame.fin n) (PPT.Trace.mul (PPT.Frame.fin n) (U*R) (V*R))) = _
  rw [mul_fin (U*R) (V*R),tr_fin ((U*R)*(V*R)),square_complex,ht]
  rfl

private theorem unweighted_native (t : ℝ) (i : Fin (P.m+1)) :
    S.balanced.unweighted t i = P.Y i*S.resolvent t := by
  change PPT.Trace.mul (PPT.Frame.fin 5) (P.Y i) (S.resolvent t) = _
  exact mul_fin _ _

theorem mixedPair5_eq (i : Fin (P.m+1)) :
    S.balanced.mixedPair S.turn i =
      (1/5:ℝ)^2*avgReal (fun t => Complex.normSq
        (resolventTracePair (S.resolvent t) (turningMatrix (P.Y 0) t) (P.Y i))) := by
  let H := S.balanced
  let R := S.resolvent
  let L := turningMatrix (P.Y 0)
  let g := fun t => Complex.normSq (resolventTracePair (R t) (L t) (P.Y i))
  have hg := S.circleContext.mixed_resolvent_continuous (P.Y i)
  have he (t : ℝ) : coupling (S.turn t) (H.unweighted t i)=(g t:ℂ) := by
    change coupling (S.turn t) (S.balanced.unweighted t i)=_
    rw [S.turn_eq,unweighted_native]
    exact coupling_native_cycle (R t) (L t) (P.Y i)
  change (1/5:ℝ)^2*(ordinaryAverage.eval (fun t => coupling (S.turn t)
    (H.unweighted t i))).re=(1/5:ℝ)^2*avgReal g
  rw [funext he,ordinary_average_real (f:=g) hg,Complex.ofReal_re]

private theorem numeric_mixed5 (a J : ℝ)
    (h : (1/(5-2))^2*a≤(5/3)^5*J-1) : (1/5)^2*a≤PPT.Five.detPrice5 J := by
  unfold PPT.Five.detPrice5
  linarith

theorem ordinary_mixed_bound :
    S.balanced.mixed S.turn ≤ S.controls.β * PPT.Five.detPrice5 (PPT.Five.detJ5
      S.controls.δ P.r5 (PPT.Finite.moment (1-S.controls.δ) (Real.sqrt (1-S.controls.δ)))
      ‖(P.Y 0).trace‖ (Real.sqrt (Real.sqrt (1-S.controls.δ)))) := by
  let H := S.balanced
  let T := S.circleContext
  let a := 1-S.controls.δ
  let M := PPT.Finite.moment a (Real.sqrt a)
  let t := Real.sqrt (Real.sqrt a)
  let m := ‖(P.Y 0).trace‖
  let J := PPT.Five.detJ5 S.controls.δ P.r5 M m t
  let C := PPT.Five.detPrice5 J
  change H.mixed S.turn ≤ S.controls.β*C
  rw [← S.balanced_beta]
  apply H.mixed_bound_of_each S.turn (C:=C)
  intro i hi
  rw [S.mixedPair5_eq]
  have hA : T.alpha=a := by
    change 1-P.δ5=1-S.controls.δ
    rw [S.delta_eq]
  have ha : 0<a := by linarith [S.controls.delta.2]
  have ht : 0<t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha)
  have hm : 0≤M := div_nonneg (by positivity) (by positivity)
  have hM : (rootMoment T.alpha)^2=M := by
    rw [hA]
    exact Real.sq_sqrt hm
  have hA' : Real.sqrt (1/Real.sqrt T.alpha)=1/t := by
    rw [hA,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  have hm' : ‖P.meanLeading‖=m/5 := by
    unfold NormalizedPencil.meanLeading m
    rw [Complex.norm_div,Complex.norm_natCast]
    rfl
  have Havg := T.averaged_mixed_pair i
  dsimp only at Havg
  have hδ : PPT.Inertia.defect complexCoordinates (P.Y 0)=S.controls.δ := S.delta_eq.symm
  rw [hM,hA',← (r5_eq (P:=P)),hm',hδ] at Havg
  have hrhs :
      (5/(5-2):ℝ)^5*(Real.sqrt (M*(1+11*P.r5^2))+(1/(5-2))*
        (1+14/5*P.r5)*(2*(m/5)*(1/t)+11/10*S.controls.δ*rootMoment T.alpha)^2)-1 =
      (5/3)^5*J - 1 := by
    unfold J PPT.Five.detJ5
    have hd : rootMoment T.alpha=Real.sqrt M := by rw [hA]; rfl
    rw [hd]
    change _ = (5/3:ℝ)^5*(Real.sqrt (M*(1+11*P.r5*P.r5))+
      (1+14/5*P.r5)*(11/10*S.controls.δ*Real.sqrt M+2*m/(5*t))^2/3)-1
    have hr : 1+11*P.r5^2=1+11*P.r5*P.r5 := by ring
    rw [hr]
    field_simp [ht.ne']
    ring
  change (1/(5-2):ℝ)^2*avgReal (fun θ => Complex.normSq
    (resolventTracePair (S.resolvent θ) (turningMatrix (P.Y 0) θ) (P.Y i))) ≤ _ at Havg
  simp only [Nat.cast_ofNat] at Havg
  rw [hrhs] at Havg
  change (1/5:ℝ)^2*avgReal (fun θ => Complex.normSq
    (resolventTracePair (S.resolvent θ) (turningMatrix (P.Y 0) θ) (P.Y i))) ≤ C
  exact numeric_mixed5 _ J Havg

end
end PPT.Concrete.FiveParameters


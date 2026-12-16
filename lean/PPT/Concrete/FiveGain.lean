import PPT.Concrete.FiveEnergy
import PPT.Finite.GainAngles

/-! The exact Cayley gain bound for the five-dimensional circle pencil. -/
namespace PPT.Concrete.FiveParameters

open Matrix
open PPT.Trace (tr)
open PPT.Inertia (BalancedInput Angles mean)
open PPT.Finite.Phase (projected projection_tests projection_count projected_square projected_trace
  projected_mean traceB traceZB)
open PPT.Inertia (signed_positive signed_den)
open PPT.Bridge.Harmonics (cayley signK)
open scoped ComplexOrder ComplexConjugate BigOperators
noncomputable section

variable {P : NormalizedPencil 5} (S : FiveParameters P)

theorem rotated_test : ordinaryAngles.toTestMean.MatrixTest S.angleTurn := by
  let H := S.balanced
  change ordinaryAngles.toTestMean.MatrixTest (H.turn cosAngle sinAngle)
  apply ordinaryAngles.toTestMean.diagonalized H.V H.W (H.rotatedValue cosAngle sinAngle)
  intro i
  exact ordinaryAngles.regular_rot H.coord (S.signed_side i)

theorem angle_moments :
    let H := S.balanced
    (∀ i, H.E.eval (fun t => H.rotatedValue cosAngle sinAngle t i) = signK (H.side i)) ∧
    (∀ i, H.E.eval (fun t => H.rotatedValue cosAngle sinAngle t i *
      H.rotatedValue cosAngle sinAngle t i) = 1) :=
  ⟨fun i => (ordinaryAngles.scalar_moments S.balanced.coord realArch (S.signed_side i)).1,
   fun i => (ordinaryAngles.scalar_moments S.balanced.coord realArch (S.signed_side i)).2⟩

private theorem projected_response5 :
    let H := S.balanced
    H.E.eval (fun t => projected (cosAngle t) (sinAngle t) (traceB H t)
      (traceZB H cosAngle sinAngle t)) =
      PPT.total (List.finRange 5) (fun i => 1-cayley (signK (H.side i)*H.z i)) := by
  let H := S.balanced
  change H.E.eval _ = _
  simp only [projected_trace,H.E.total_comm]
  apply congrArg (PPT.total _)
  funext i
  have he : signK (K := ℂ) (H.side i)*signK (H.side i)=1 := by
    cases H.side i <;> simp [signK]
  exact projected_mean H.E H.positivity.unital (H.z i) _ he
    (signed_den H.coord _ (signed_positive H.coord _ _ (S.signed_side i)))
    cosAngle sinAngle (fun t => H.r t i) (fun t => H.rotatedValue cosAngle sinAngle t i)
    (fun t => S.resolved t i) (fun _ => rfl) (S.angle_moments.1 i) (S.angle_moments.2 i)

private theorem projected_defect5 :
    let H := S.balanced
    (5:ℝ) - PPT.Finite.skew (PPT.Finite.Roots.root (1-S.controls.δ)) ≤
      H.coord.re (PPT.total (List.finRange 5) (fun i => 1-cayley (signK (H.side i)*H.z i))) := by
  let H := S.balanced
  let D := List.finRange 5
  let t := PPT.Finite.Roots.root (1-S.controls.δ)
  have ht := PPT.Finite.Roots.nn (1-S.controls.δ)
  have hs : t^2=1-S.controls.δ := PPT.Finite.Roots.sq _ (by linarith [S.controls.delta.2])
  have hu (i : Fin 5) (_ : i∈D) : H.coord.re (PPT.Trace.sq (H.z i)) ≤ 1 := by
    have hh := (S.eig_parts i).2
    exact (H.coord.norm _).trans_le hh
  have hk : PPT.Analytic.total D (fun i => 1-H.coord.re (H.z i*H.z i)) = 1-t^2 := by
    have he (i : Fin 5) : 1-H.coord.re (H.z i*H.z i) =
        1-(PPT.Inertia.magnitude (P.z i).re)^2+(P.z i).im^2 := by
      rw [H.coord.second,(PPT.Inertia.magnitude_laws _).2.2.2.1]
      change 1-((P.z i).re^2-(P.z i).im^2) = _
      ring
    simp only [he,hs,sub_sub_cancel,S.delta_eq]
    simpa only [sub_sub_cancel] using S.disk.2.2.1
  exact projection_count H.coord D H.z H.side (fun i _ => S.signed_side i) hu ht hk

theorem gain_lower :
    PPT.Five.gain5 S.controls.β (PPT.Finite.Roots.root (1-S.controls.δ)) ≤
      (2*S.balanced.β-S.balanced.β^2)*S.balanced.gain S.angleTurn := by
  let H := S.balanced
  let A := ordinaryAngles
  let t := PPT.Finite.Roots.root (1-S.controls.δ)
  let a := H.coord.re (PPT.total (List.finRange 5) (fun i => 1-cayley (signK (H.side i)*H.z i)))
  have hb : A.toTestMean.MatrixTest H.B :=
    A.toTestMean.product (A.toTestMean.const_matrix (H.Y 0)) S.angular_test
  have hp := projection_tests A _ _ (A.toTestMean.trace hb)
    (A.toTestMean.trace (A.toTestMean.product S.rotated_test hb))
  have hs := projected_square H.coord H.E H.positivity.unital A.c A.q _ _
    A.hc A.hq A.ht hp
  change (H.coord.re (H.E.eval (fun t => projected (cosAngle t) (sinAngle t) (traceB H t)
    (traceZB H cosAngle sinAngle t))))^2 ≤ _ at hs
  rw [S.projected_response5] at hs
  have hgain : (1/5:ℝ)^2*a^2 ≤ H.gain S.angleTurn := by
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have ht := PPT.Finite.Roots.nn (1-S.controls.δ)
  have hu : 0 < 1+t := by change 0<1+PPT.Finite.Roots.root (1-S.controls.δ); linarith
  have hk : PPT.Finite.skew t ≤ 1 := by
    unfold PPT.Finite.skew
    rw [div_le_iff₀ hu]
    linarith
  have ha : (5:ℝ)-PPT.Finite.skew t ≤ a := S.projected_defect5
  have ha0 : 0 ≤ (5:ℝ)-PPT.Finite.skew t := by linarith
  have hd := pow_le_pow_left₀ ha0 ha 2
  have hd' := mul_le_mul_of_nonneg_left hd (sq_nonneg (1/5:ℝ))
  have hβ : 0 ≤ 2*S.controls.β-S.controls.β^2 := by
    have hb := S.controls.beta
    nlinarith [mul_nonneg hb.1 (show 0≤2-S.controls.β by linarith)]
  have hForm : (1-(1-t)/(5*(1+t)))^2 = (1/5:ℝ)^2*(5-PPT.Finite.skew t)^2 := by
    unfold PPT.Finite.skew
    field_simp [hu.ne']
  change PPT.Five.gain5 S.controls.β t ≤ (2*H.β-H.β^2)*H.gain S.angleTurn
  rw [S.balanced_beta]
  unfold PPT.Five.gain5
  rw [hForm,← pow_two S.controls.β]
  exact mul_le_mul_of_nonneg_left (hd'.trans hgain) hβ

end
end PPT.Concrete.FiveParameters


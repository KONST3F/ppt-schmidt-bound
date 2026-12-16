
import PPT.Four.BoundaryGlue
import PPT.Four.PolarThetaFace
import PPT.Four.PolarScheduleCore

/-! The exact glued primitive has equal signed fluxes on every pair
of opposite faces of the ordinary polar box. -/
namespace PPT.Four.ActualBoundary

open PPT.Four.AngularCoordinates PPT.Four.FaceCoordinateData
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.PhaseConnection
open PPT.Four.ExteriorFace PPT.Four.ExteriorPeriod PPT.Four.PolarForms
open PPT.Four.PolarIncidence PPT.Four.PolarThetaFace PPT.Four.PolarSchedule
open PPT.Four.BoxStokes
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

private theorem connection_radial {i k : Fin 19} {a : ℝ} (hk : IsPhase k)
    (hz : ∀ x : E, x i=a → weightAt x k=0) (e : Components) :
    RadialData i k a (connection e) := by
  have ha : RadialData i k a θL := theta_radial hk hz 0
  have hb : RadialData i k a θM := theta_radial hk hz 1
  have hc : RadialData i k a θR := theta_radial hk hz 2
  obtain ⟨b,e⟩ := e
  cases b
  · change RadialData i k a (connectionBool false)
    rw [connectionBool_false,← zero_sub θL]
    exact ((FaceData.zero.sub ha).add hb).add hc
  · change RadialData i k a (connectionBool true)
    rw [connectionBool_true]
    exact (ha.sub hb).add hc

private theorem connection_periodic {i : Fin 19} (hi : IsPhase i) (e : Components) :
    EvalPeriodic ((2*Real.pi) • axis i) (connection e) := by
  have ha : EvalPeriodic ((2*Real.pi) • axis i) θL := theta_period hi _ 0
  have hb : EvalPeriodic ((2*Real.pi) • axis i) θM := theta_period hi _ 1
  have hc : EvalPeriodic ((2*Real.pi) • axis i) θR := theta_period hi _ 2
  obtain ⟨b,e⟩ := e
  cases b
  · change EvalPeriodic ((2*Real.pi) • axis i) (connectionBool false)
    rw [connectionBool_false]
    exact (ha.neg.add hb).add hc
  · change EvalPeriodic ((2*Real.pi) • axis i) (connectionBool true)
    rw [connectionBool_true]
    exact (ha.sub hb).add hc

private abbrev actualSteps (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0) :=
  steps (cutoffCorrection R h connection)

private theorem actual_primitive_radial (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    {i k : Fin 19} {a : ℝ} (hk : IsPhase k) (hz : ∀ x : E, x i=a → weightAt x k=0) :
    RadialData i k a (gluedPrimitive θL θM θR (actualSteps R h)) := by
  apply gluedPrimitive_radial (theta_radial hk hz 0) (theta_radial hk hz 1) (theta_radial hk hz 2)
  intro q hq
  obtain ⟨e,rfl⟩ := steps_mem (cutoffCorrection R h connection) q hq
  have hc := connection_radial hk hz e
  exact ⟨radialData_D hc,cutoffCorrection_radial R h hk hz connection e hc⟩

private theorem actual_primitive_periodic (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    {i : Fin 19} (hi : IsPhase i) :
    EvalPeriodic ((2*Real.pi) • axis i) (gluedPrimitive θL θM θR (actualSteps R h)) := by
  apply gluedPrimitive_periodic (theta_period hi _ 0) (theta_period hi _ 1) (theta_period hi _ 2)
  intro q hq
  obtain ⟨e,rfl⟩ := steps_mem (cutoffCorrection R h connection) q hq
  have hc := connection_periodic hi e
  exact ⟨eval_periodic_D hc,cutoffCorrection_periodic R h hi connection e hc⟩

theorem actual_scalarFlux_pairs (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (i : Fin 19) (x : Fin 18→ℝ) :
    scalarFlux (gluedPrimitive θL θM θR (steps (cutoffCorrection R h connection)))
        (Fin.insertNth (α:=fun _ => ℝ) i (upper i) x) i =
      scalarFlux (gluedPrimitive θL θM θR (steps (cutoffCorrection R h connection)))
        (Fin.insertNth (α:=fun _ => ℝ) i (lower i) x) i := by
  apply paired_scalarFlux _ (fun j hj=>actual_primitive_periodic R h hj) _ _ i x
  · intro j hj
    obtain ⟨k,hk,hkj,hz⟩ := radial_lower_uniform hj
    exact ⟨k,hkj,actual_primitive_radial R h hk hz⟩
  · intro j hj
    obtain ⟨k,hk,hkj,hz⟩ := radial_upper_uniform hj
    exact ⟨k,hkj,actual_primitive_radial R h hk hz⟩

end
end PPT.Four.ActualBoundary


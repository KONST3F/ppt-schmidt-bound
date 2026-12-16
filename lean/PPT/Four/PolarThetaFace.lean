import PPT.Four.FaceTheta
import PPT.Four.PolarForms
import Mathlib.Tactic.FinCases

/-! All three actual polar connections and their curvatures on box faces. -/
namespace PPT.Four.PolarThetaFace

open PPT.Four.AngularCoordinates PPT.Four.FaceCoordinateData
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.PhaseConnection
open PPT.Four.FaceWedge PPT.Four.FaceTheta
open PPT.Four.PolarForms
noncomputable section

local notation "Radial" => (fun i k a => ExteriorFace.FaceData (faceRestrict i)
  (ExteriorFace.fixedSubalgebra (faceRestrict k)) i k a)

private theorem left_weight (x : E) (j : Fin 4) :
    (smoothWeight radialL j).val x=weightAt x (leftP j) := by
  rw [weightAt_left]
  rfl

private theorem middle_weight (x : E) (j : Fin 4) :
    (smoothWeight radialM j).val x=weightAt x (midP j) := by
  rw [weightAt_middle]
  rfl

private theorem right_weight (x : E) (j : Fin 3) :
    (smoothWeight radialR j).val x=weightAt x (rightP j) := by
  rw [weightAt_right]
  rfl

theorem theta_radial {i k : Fin 19} {a : ℝ} (hk : IsPhase k)
    (hw : ∀ x : E, x i=a → weightAt x k=0) (b : Fin 3) :
    Radial i k a (θ b) := by
  fin_cases b
  · exact theta_faceData leftP (smoothWeight radialL) left_weight hk hw
  · exact theta_faceData midP (smoothWeight radialM) middle_weight hk hw
  · exact theta_faceData rightP (smoothWeight radialR) right_weight hk hw

theorem Dtheta_radial {i k : Fin 19} {a : ℝ} (hk : IsPhase k)
    (hw : ∀ x : E, x i=a → weightAt x k=0) (b : Fin 3) :
    Radial i k a (D (θ b)) :=
  (theta_radial hk hw b).D (normal_dx_zero _) (tangent_dx_mem _ _)

theorem theta_period {k : Fin 19} (hk : IsPhase k) (t : ℝ) (b : Fin 3) :
    ExteriorPeriod.EvalPeriodic (t • axis k) (θ b) := by
  fin_cases b
  · exact theta_periodic leftP (smoothWeight radialL) left_weight hk t
  · exact theta_periodic midP (smoothWeight radialM) middle_weight hk t
  · exact theta_periodic rightP (smoothWeight radialR) right_weight hk t

theorem Dtheta_period {k : Fin 19} (hk : IsPhase k) (t : ℝ) (b : Fin 3) :
    ExteriorPeriod.EvalPeriodic (t • axis k) (D (θ b)) :=
  ExteriorPeriod.eval_periodic_D (theta_period hk t b)

end
end PPT.Four.PolarThetaFace


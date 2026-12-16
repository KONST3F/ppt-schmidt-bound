import PPT.Four.AngularWedgeModel
import PPT.Four.SmoothExterior

/-! Exact positive scalar for the model curvature product in `Fin 19` box coordinates. -/
namespace PPT.Four.AngularWedgeEvaluation

open PPT.Four.AngularCoordinates PPT.Four.AngularMeasure PPT.Four.AngularDeterminant
open PPT.Four.AngularWedgeFactor PPT.Four.AngularWedgeModel
open PPT.Four.SmoothExterior
open ExteriorAlgebra
open scoped BigOperators
noncomputable section

abbrev DBox := Module.Dual ℝ E
abbrev WBox := ExteriorAlgebra ℝ DBox

def covectorPullback : D →ₗ[ℝ] DBox := precompose chartLinear.toLinearMap
def formPullback : W →ₐ[ℝ] WBox := ExteriorAlgebra.map covectorPullback

def boxL : Module.Dual ℝ (Factor 3) →ₗ[ℝ] DBox := covectorPullback.comp liftL
def boxM : Module.Dual ℝ (Factor 3) →ₗ[ℝ] DBox := covectorPullback.comp liftM
def boxR : Module.Dual ℝ (Factor 2) →ₗ[ℝ] DBox := covectorPullback.comp liftR

def thetaBoxL (x : E) : WBox := thetaLift boxL (chart x).1
def thetaBoxM (x : E) : WBox := thetaLift boxM (chart x).2.1
def thetaBoxR (x : E) : WBox := thetaLift boxR (chart x).2.2
def omegaBoxL (x : E) : WBox := curvatureLift boxL (chart x).1.1
def omegaBoxM (x : E) : WBox := curvatureLift boxM (chart x).2.1.1
def omegaBoxR (x : E) : WBox := curvatureLift boxR (chart x).2.2.1

theorem pull_theta {n : Nat} (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] D) (p : Factor n) :
    formPullback (thetaLift L p) = thetaLift (covectorPullback.comp L) p := by
  simp [formPullback,thetaLift]

theorem pull_curvature {n : Nat} (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] D) (t : Fin n → ℝ) :
    formPullback (curvatureLift L t) = curvatureLift (covectorPullback.comp L) t := by
  simp [formPullback,curvatureLift,PPT.Four.AngularWedgeCore.pair]

def weightedBox (x : E) : WBox :=
  thetaBoxL x * thetaBoxM x * thetaBoxR x *
    ((-omegaBoxL x + omegaBoxM x + omegaBoxR x)^4 *
      (omegaBoxL x - omegaBoxM x + omegaBoxR x)^4)

theorem weightedBox_eq (x : E) :
    weightedBox x = formPullback (weightedCurvatureForm (chart x)) := by
  simp [weightedBox,weightedCurvatureForm,thetaL,thetaM,thetaR,omegaL,omegaM,omegaR,
    thetaBoxL,thetaBoxM,thetaBoxR,omegaBoxL,omegaBoxM,omegaBoxR,boxL,boxM,boxR,
    pull_theta,pull_curvature]

def scalarBox (w : WBox) : ℝ := evalWedge (fun j : Fin 19 => Pi.single j (1:ℝ)) w

theorem scalar_model_value (x : E) :
    scalarBox (formPullback (modelForm (chart x))) = modelDensity x := by
  rw [scalarBox,modelForm_eq,map_nsmul,map_nsmul,formPullback,ExteriorAlgebra.map_apply_ιMulti,
     evalWedge_same]
  change 72 • (modelEval (chart x)).transpose.det = _
  rw [Matrix.det_transpose]
  have h := modelEval_density x
  norm_num [nsmul_eq_mul,Nat.factorial] at h ⊢
  exact h

theorem scalar_weighted_value (x : E) :
    scalarBox (weightedBox x) = 80 * modelDensity x := by
  rw [weightedBox_eq,weightedModel_eq,map_nsmul]
  unfold scalarBox
  rw [map_nsmul]
  change 80 • scalarBox (formPullback (modelForm (chart x))) = _
  rw [scalar_model_value]
  norm_num [nsmul_eq_mul]

theorem integrated_model_strictly_positive :
    0 < ∫ x in Set.Icc lower upper, scalarBox (weightedBox x) := by
  simp_rw [scalar_weighted_value]
  exact weighted_integral_pos

end
end PPT.Four.AngularWedgeEvaluation

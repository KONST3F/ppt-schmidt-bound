import PPT.Four.FaceSafe
import PPT.Four.FaceDerivativeData
import PPT.Four.ExteriorFace

/-! Dormant phase safety of weighted angular connections on a radial hyperplane. -/
namespace PPT.Four.FaceTheta

open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC
open PPT.Four.FaceCoordinateData PPT.Four.FaceSafe PPT.Four.FaceWedge
open PPT.Four.AngularCoordinates
noncomputable section

local notation "L" => (Module.Dual ℝ E)
local notation "D" => (extD E L axis coord)

/-- A family whose coefficients are exactly the selected flattening of the chart weights. -/
def theta {J : Type*} [Fintype J] (ι : J → Fin 19) (f : J → Smooth E) : Form E L :=
  ∑ j, ofScalar E L (f j) * oneForm E L (coord (ι j))

theorem theta_safe {J : Type*} [Fintype J] (ι : J → Fin 19) (f : J → Smooth E)
    (hmatch : ∀ x j, (f j).val x=weightAt x (ι j))
    {i k : Fin 19} (p : E) (hw : weightAt p k=0) :
    Safe i k p (theta ι f) := by
  apply Safe.sum
  intro j _
  apply safe_weighted_coord
  by_cases hj : ι j=k
  · exact Or.inr (by rw [hmatch,hj,hw])
  · exact Or.inl hj

theorem Dtheta_safe {J : Type*} [Fintype J] (ι : J → Fin 19) (f : J → Smooth E)
    (hmatch : ∀ x j, (f j).val x=weightAt x (ι j))
    {i k : Fin 19} (p : E) (hk : IsPhase k) (hw : ∀ x : E, x i=p i → weightAt x k=0) :
    Safe i k p (D (theta ι f)) := by
  rw [theta,map_sum]
  apply Safe.sum
  intro j _
  apply safe_D_weighted_coord
  · by_cases hj : ι j=k
    · refine Or.inr (fun l hl => ?_)
      apply fderiv_tangent_zero_of_face (f j).val p hl ((smooth_smooth E _).differentiable (by simp) p)
      intro x hx
      rw [hmatch,hj,hw _ hx]
    · exact Or.inl hj
  · apply fderiv_axis_zero_of_constant (f j).val p k ((smooth_smooth E _).differentiable (by simp) p)
    intro s
    rw [hmatch,hmatch,phase_weight_fixed p hk s]

theorem normal_dx_zero (i : Fin 19) :
    faceRestrict i (ExteriorFace.dx i) = 0 := by
  simp [ExteriorFace.dx]

theorem tangent_dx_mem (i k j : Fin 19) (hji : j≠i) (hjk : j≠k) :
    faceRestrict i (ExteriorFace.dx j) ∈ ExteriorFace.fixedSubalgebra (faceRestrict k) := by
  change faceRestrict k (faceRestrict i (ExteriorFace.dx j)) = faceRestrict i (ExteriorFace.dx j)
  simp [ExteriorFace.dx,pullTangent_coord_ne _ _ hji,pullTangent_coord_ne _ _ hjk]

theorem theta_faceData {J : Type*} [Fintype J] (ι : J → Fin 19) (f : J → Smooth E)
    (hmatch : ∀ x j, (f j).val x=weightAt x (ι j))
    {i k : Fin 19} {a : ℝ} (hk : IsPhase k) (hw : ∀ x : E, x i=a → weightAt x k=0) :
    ExteriorFace.FaceData (faceRestrict i) (ExteriorFace.fixedSubalgebra (faceRestrict k)) i k a
      (theta ι f) := by
  unfold theta
  apply ExteriorFace.FaceData.finsetSum
  intro j _
  apply ExteriorFace.FaceData.scalarCovector
  · intro x _ t
    rw [hmatch,hmatch,phase_weight_fixed x hk t]
  · intro h x hx
    rw [hmatch,h,hw x hx]
  · exact normal_dx_zero _
  · intro l hl hk
    exact tangent_dx_mem _ _ _ hl hk

theorem Dtheta_faceData {J : Type*} [Fintype J] (ι : J → Fin 19) (f : J → Smooth E)
    (hmatch : ∀ x j, (f j).val x=weightAt x (ι j))
    {i k : Fin 19} {a : ℝ} (hk : IsPhase k) (hw : ∀ x : E, x i=a → weightAt x k=0) :
    ExteriorFace.FaceData (faceRestrict i) (ExteriorFace.fixedSubalgebra (faceRestrict k)) i k a
      (D (theta ι f)) :=
  (theta_faceData ι f hmatch hk hw).D (normal_dx_zero _) (tangent_dx_mem _ _)

theorem theta_periodic {J : Type*} [Fintype J] (ι : J → Fin 19) (f : J → Smooth E)
    (hmatch : ∀ x j, (f j).val x=weightAt x (ι j))
    {k : Fin 19} (hk : IsPhase k) (t : ℝ) :
    ExteriorPeriod.EvalPeriodic (t • axis k) (theta ι f) := by
  apply ExteriorPeriod.EvalPeriodic.finset_sum
  intro j _
  apply ExteriorPeriod.EvalPeriodic.mul
  · apply ExteriorPeriod.EvalPeriodic.ofScalar
    intro x
    change (f j).val (translate x k t)=(f j).val x
    rw [hmatch,hmatch,phase_weight_fixed x hk t]
  · exact ExteriorPeriod.EvalPeriodic.ofWedge _

theorem Dtheta_periodic {J : Type*} [Fintype J] (ι : J → Fin 19) (f : J → Smooth E)
    (hmatch : ∀ x j, (f j).val x=weightAt x (ι j))
    {k : Fin 19} (hk : IsPhase k) (t : ℝ) :
    ExteriorPeriod.EvalPeriodic (t • axis k) (D (theta ι f)) :=
  ExteriorPeriod.eval_periodic_D (theta_periodic ι f hmatch hk t)

end
end PPT.Four.FaceTheta


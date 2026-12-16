
import PPT.Four.PolarPhaseConnection
import PPT.Four.ExteriorFace
import PPT.Four.FaceWedge

/-! Raw polar cutoff corrections respect radial-face dormancy and
paired phase periodicity. This is a face calculation; no gauge change
is needed for it. -/
namespace PPT.Four.PolarIncidence

open PPT.Four.AngularCoordinates PPT.Four.FaceCoordinateData
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.ExteriorFace PPT.Four.ExteriorPeriod
open PPT.Four.FaceWedge
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 130000

private theorem cutoff_coefficients_pointwise (R : FrameMat)
    (h : ∀ p : E, ∃ e, boxComponents R e p≠0) {x y : E}
    (hy : ∀ e, boxComponents R e x=boxComponents R e y) (e : Components) :
    (smoothU R e).val x=(smoothU R e).val y ∧
    (smoothV R e).val x=(smoothV R e).val y ∧
    (smoothAmp R h e).val x=(smoothAmp R h e).val y ∧
    (smoothChi R h e).val x=(smoothChi R h e).val y := by
  obtain ⟨hb,hc⟩ := SmoothCutoff.coefficients_of_values_eq (boxComponents R) hy e
  exact ⟨congrArg Complex.re (hy e),congrArg Complex.im (hy e),hc,hb⟩

private theorem pullTangent_coord_drop (i j : Fin 19) (h : j≠i) :
    pullTangent i (coord j)=coord j := by
  ext v
  simp [coord,h]

private theorem pullTangent_coord_drop_self (i : Fin 19) : pullTangent i (coord i)=0 := by
  ext v
  simp [coord]

/-- The two restrictions used by the radial-face boundary argument. -/
abbrev RadialData (j k : Fin 19) (a : ℝ) (ω : BoxForms) : Prop :=
  FaceData (faceRestrict j) (fixedSubalgebra (faceRestrict k)) j k a ω

theorem radialData_D {j k : Fin 19} {a : ℝ} {ω : BoxForms} (h : RadialData j k a ω) :
    RadialData j k a (PhaseConnection.D ω) := by
  apply h.D
  · simp [dx,pullTangent_coord_drop_self]
  · intro l h₁ h₂
    change faceRestrict k (faceRestrict j (dx l))=faceRestrict j (dx l)
    simp [dx,pullTangent_coord_drop _ _ h₁,pullTangent_coord_drop _ _ h₂]

theorem cutoffCorrection_radial (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    {j k : Fin 19} {a : ℝ} (hk : IsPhase k)
    (hzero : ∀ x : E, x j=a → weightAt x k=0)
    (conn : Components→BoxForms) (e : Components) (hconn : RadialData j k a (conn e)) :
    RadialData j k a (cutoffCorrection R h conn e) := by
  have he (x : E) (hx : x j=a) (t : ℝ) :
      ∀ e, boxComponents R e (translate x k t)=boxComponents R e x :=
    fun e=>congrFun (dormant_translate R x hk (hzero x hx) t).1 e
  have hu : ∀ x : E, x j=a → ∀ t, (smoothU R e).val (translate x k t)=(smoothU R e).val x :=
    fun x hx t => (cutoff_coefficients_pointwise R h (he x hx t) e).1
  have hv : ∀ x : E, x j=a → ∀ t, (smoothV R e).val (translate x k t)=(smoothV R e).val x :=
    fun x hx t => (cutoff_coefficients_pointwise R h (he x hx t) e).2.1
  have hc : ∀ x : E, x j=a → ∀ t, (smoothAmp R h e).val (translate x k t)=(smoothAmp R h e).val x :=
    fun x hx t => (cutoff_coefficients_pointwise R h (he x hx t) e).2.2.1
  have hb : ∀ x : E, x j=a → ∀ t, (smoothChi R h e).val (translate x k t)=(smoothChi R h e).val x :=
    fun x hx t => (cutoff_coefficients_pointwise R h (he x hx t) e).2.2.2
  unfold cutoffCorrection
  apply FaceData.phaseCorrection (FaceData.scalar hu) (FaceData.scalar hv)
    (FaceData.scalar hc) (FaceData.scalar hb) hconn
  · simp [dx,pullTangent_coord_drop_self]
  · intro l h₁ h₂
    change faceRestrict k (faceRestrict j (dx l))=faceRestrict j (dx l)
    simp [dx,pullTangent_coord_drop _ _ h₁,pullTangent_coord_drop _ _ h₂]

theorem cutoffCurvature_radial (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    {j k : Fin 19} {a : ℝ} (hk : IsPhase k)
    (hzero : ∀ x : E, x j=a → weightAt x k=0)
    (conn : Components→BoxForms) (e : Components) (hconn : RadialData j k a (conn e)) :
    RadialData j k a (cutoffCurvature R h conn e) :=
  (radialData_D hconn).add (radialData_D (cutoffCorrection_radial R h hk hzero conn e hconn))

theorem cutoffCorrection_periodic (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    {j : Fin 19} (hj : IsPhase j) (conn : Components→BoxForms) (e : Components)
    (hconn : EvalPeriodic ((2*Real.pi) • axis j) (conn e)) :
    EvalPeriodic ((2*Real.pi) • axis j) (cutoffCorrection R h conn e) := by
  let v : E := (2*Real.pi) • axis j
  have he (x : E) : ∀ e, boxComponents R e (x+v)=boxComponents R e x :=
    fun e=>congrFun (phase_translate R x hj).1 e
  have hu (x : E) : (smoothU R e).val (x+v)=(smoothU R e).val x :=
    (cutoff_coefficients_pointwise R h (he x) e).1
  have hv (x : E) : (smoothV R e).val (x+v)=(smoothV R e).val x :=
    (cutoff_coefficients_pointwise R h (he x) e).2.1
  have hc (x : E) : (smoothAmp R h e).val (x+v)=(smoothAmp R h e).val x :=
    (cutoff_coefficients_pointwise R h (he x) e).2.2.1
  have hb (x : E) : (smoothChi R h e).val (x+v)=(smoothChi R h e).val x :=
    (cutoff_coefficients_pointwise R h (he x) e).2.2.2
  exact eval_periodic_phaseCorrection hu hv hc hb hconn

theorem cutoffCurvature_periodic (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    {j : Fin 19} (hj : IsPhase j) (conn : Components→BoxForms) (e : Components)
    (hconn : EvalPeriodic ((2*Real.pi) • axis j) (conn e)) :
    EvalPeriodic ((2*Real.pi) • axis j) (cutoffCurvature R h conn e) :=
  (eval_periodic_D hconn).add (eval_periodic_D (cutoffCorrection_periodic R h hj conn e hconn))

end
end PPT.Four.PolarIncidence


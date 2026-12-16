
import PPT.Four.PolarCutoff
import PPT.Four.PhaseConnection

/-! Actual smooth phase coefficients, and exact vanishing of one
corrected curvature at each point of the nineteen-dimensional box. -/
namespace PPT.Four.PolarIncidence

open scoped Topology
open PPT.Four.AngularCoordinates PPT.Four.SmoothExterior PPT.Four.PhaseConnection
open Filter
noncomputable section

abbrev Components := Bool × QB
abbrev BoxForms := Form E (Module.Dual ℝ E)

def smoothU (R : FrameMat) (e : Components) : Smooth E :=
  ⟨fun p => (boxComponents R e p).re,
    by change ContDiff ℝ (⊤ : ℕ∞) (fun p => (boxComponents R e p).re)
       exact Complex.reCLM.contDiff.comp (boxComponents_smooth R e)⟩

def smoothV (R : FrameMat) (e : Components) : Smooth E :=
  ⟨fun p => (boxComponents R e p).im,
    by change ContDiff ℝ (⊤ : ℕ∞) (fun p => (boxComponents R e p).im)
       exact Complex.imCLM.contDiff.comp (boxComponents_smooth R e)⟩

def smoothChi (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0) (e : Components) : Smooth E :=
  ⟨SmoothCutoff.chi (boxComponents R) e, (box_cutoff_patch R h).smooth_chi e⟩

def smoothAmp (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0) (e : Components) : Smooth E :=
  ⟨SmoothCutoff.amplitude (boxComponents R) e, (box_cutoff_patch R h).smooth_amplitude e⟩

@[simp] theorem smoothU_apply (R : FrameMat) (e : Components) (p : E) :
    (smoothU R e).val p=(boxComponents R e p).re := rfl
@[simp] theorem smoothV_apply (R : FrameMat) (e : Components) (p : E) :
    (smoothV R e).val p=(boxComponents R e p).im := rfl
@[simp] theorem smoothChi_apply (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    (e : Components) (p : E) : (smoothChi R h e).val p=SmoothCutoff.chi (boxComponents R) e p := rfl
@[simp] theorem smoothAmp_apply (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    (e : Components) (p : E) : (smoothAmp R h e).val p=SmoothCutoff.amplitude (boxComponents R) e p := rfl

theorem smoothCutoff_identity (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    (e : Components) (p : E) :
    (smoothAmp R h e).val p *
      ((smoothU R e).val p*(smoothU R e).val p+(smoothV R e).val p*(smoothV R e).val p) =
      (smoothChi R h e).val p :=
  (box_cutoff_patch R h).cancellation e p

def cutoffCorrection (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    (conn : Components → BoxForms) (e : Components) : BoxForms :=
  phaseCorrection (smoothU R e) (smoothV R e) (smoothAmp R h e) (smoothChi R h e) (conn e)

def cutoffCurvature (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    (conn : Components → BoxForms) (e : Components) : BoxForms :=
  D (conn e)+D (cutoffCorrection R h conn e)

theorem cutoff_corrected_zero_at_some (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p ≠ 0)
    (conn : Components → BoxForms) (p : E) :
    ∃ e, evalAt E (Module.Dual ℝ E) p (cutoffCurvature R h conn e) = 0 := by
  obtain ⟨e,he⟩ := (box_cutoff_patch R h).core p
  refine ⟨e,?_⟩
  have hb : (smoothChi R h e).val =ᶠ[𝓝 p] (fun _=> (1:ℝ)) :=
    he.mono (fun _ hq=>hq.1)
  exact phaseCorrection_cancels p (smoothU R e) (smoothV R e) (smoothAmp R h e) (smoothChi R h e)
    (conn e) (smoothCutoff_identity R h e) hb

end
end PPT.Four.PolarIncidence


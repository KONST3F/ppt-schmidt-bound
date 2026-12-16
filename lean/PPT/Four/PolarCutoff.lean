
import PPT.Four.SmoothCutoff
import PPT.Four.PolarIncidence
import PPT.Four.AngularCoordinates

/-! The cutoff patch instantiated on the ordinary eight-component
polar section in the ordered box coordinates. Common phase shifts fix
its scalar coefficients. -/
namespace PPT.Four.PolarIncidence

open scoped ComplexConjugate
open PPT.Four.Angles PPT.Four.AngularCoordinates
noncomputable section

def boxComponents (R : FrameMat) (e : Bool × QB) (p : E) : ℂ :=
  sectionValue R (chart p) e

theorem boxComponents_smooth (R : FrameMat) (e : Bool × QB) :
    ContDiff ℝ (⊤ : ℕ∞) (boxComponents R e) :=
  ((section_smooth R e).of_le le_top).comp chart.toContinuousLinearMap.contDiff

theorem box_cutoff_patch (R : FrameMat) (hnonzero : ∀ p : E, ∃ e, boxComponents R e p ≠ 0) :
    SmoothCutoff.Patch (boxComponents R) :=
  SmoothCutoff.smoothCutoffPatch (boxComponents R) (by simp) (boxComponents_smooth R) hnonzero

theorem box_cutoff_patch_of_no_zero (R : FrameMat)
    (h : ¬∃ p : Parameters, ∀ e, sectionValue R p e = 0) :
    SmoothCutoff.Patch (boxComponents R) := by
  apply box_cutoff_patch
  intro p
  by_contra! hzero
  exact h ⟨chart p,hzero⟩

def boxShift (p : E) (s t u : ℝ) : E := chart.symm (shift (chart p) s t u)

theorem boxComponents_phase (R : FrameMat) (p : E) (s t u : ℝ) (e : Bool × QB) :
    boxComponents R e (boxShift p s t u) =
      (phase u * conj (phase (phaseSelect s t e.1)) *
        phase (phaseSelect s t (!e.1))) * boxComponents R e p := by
  unfold boxComponents boxShift
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact section_phase R (chart p) s t u e

theorem box_cutoff_shift (R : FrameMat) (p : E) (s t u : ℝ) (e : Bool × QB) :
    SmoothCutoff.chi (boxComponents R) e (boxShift p s t u) = SmoothCutoff.chi (boxComponents R) e p ∧
    SmoothCutoff.amplitude (boxComponents R) e (boxShift p s t u) = SmoothCutoff.amplitude (boxComponents R) e p := by
  let c := fun j : Bool × QB =>
    phase u * conj (phase (phaseSelect s t j.1)) * phase (phaseSelect s t (!j.1))
  refine SmoothCutoff.coefficients_of_phases_eq (boxComponents R) (e := c) (fun j=> ?_)
    (fun j=>boxComponents_phase R p s t u j) e
  unfold c
  simp only [Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_conj,norm_phase,one_mul,one_pow]

end
end PPT.Four.PolarIncidence


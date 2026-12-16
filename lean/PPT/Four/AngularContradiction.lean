import PPT.Four.AngularWedgeEvaluation
import PPT.Four.ExteriorFTC

/-!
Glue between the exactly normalized positive model and the opposing
box Stokes/FTC gate. An actual matching-boundary primitive must be
constructed separately from the no-zero hypothesis.
-/
namespace PPT.Four.AngularContradiction

open PPT.Four.AngularCoordinates PPT.Four.AngularWedgeEvaluation
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC

noncomputable section

/-- Opposite oriented faces carry the same normal coefficient. -/
def MatchedBoundary (η : Form E DBox) : Prop :=
  ∀ (i : Fin 19) (x : Fin 18 → ℝ),
    x ∈ Set.Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove) →
    scalarFlux η (Fin.insertNth (α := fun _ => ℝ) i (upper i) x) i =
      scalarFlux η (Fin.insertNth (α := fun _ => ℝ) i (lower i) x) i

private theorem scalarBox_axis (w : WBox) : (evalWedge (axis (n:=18))) w = scalarBox w := by
  unfold scalarBox axis
  rfl

theorem scalar_value_of_eval (η : Form E DBox) (p : E) (w : WBox)
    (h : evalAt E DBox p η = w) : (scalarTop η).val p = scalarBox w := by
  calc
    _ = evalWedge (axis (n:=18)) (evalAt E DBox p η) :=
      pairSmooth_eval E DBox (evalWedge (axis (n:=18))) η p
    _ = evalWedge (axis (n:=18)) w := congrArg (evalWedge (axis (n:=18))) h
    _ = _ := scalarBox_axis w

set_option maxRecDepth 16000 in
/-- The actual weighted curvature product cannot be the derivative of
an eighteen-form with identical opposite-face fluxes. -/
theorem no_matched_boundary_primitive (η : Form E DBox) (hf : MatchedBoundary η)
    (he : ∀ p ∈ Set.Icc lower upper,
      evalAt E DBox p (extD E DBox axis coord η) = weightedBox p) : False := by
  have H0 := scalarTop_extD_integral_zero lower upper
    (fun j => (lower_lt_upper j).le) η hf
  have Hp (p : E) (hp : p ∈ Set.Icc lower upper) :
      (scalarTop (extD E DBox axis coord η)).val p = scalarBox (weightedBox p) := by
    exact scalar_value_of_eval (extD E DBox axis coord η) p (weightedBox p) (he p hp)
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc Hp] at H0
  exact (ne_of_gt integrated_model_strictly_positive) H0

end
end PPT.Four.AngularContradiction

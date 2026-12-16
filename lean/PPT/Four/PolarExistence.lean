import PPT.Four.PolarHorizontal
import PPT.Four.PolarSchedule
import PPT.Four.ActualBoundary
import PPT.Four.BoxStokes

/-! The 4 × 4 product-incidence existence proof over the actual complex scalars. -/
namespace PPT.Four.PolarExistence

open PPT.Four.AngularCoordinates PPT.Four.PolarForms
open PPT.Four.PolarIncidence PPT.Four.PolarSchedule PPT.Four.PolarHorizontal
open PPT.Four.ExteriorGrading PPT.Four.PhaseConnection PPT.Four.ExteriorFTC
open PPT.Four.SmoothExterior PPT.Four.AngularHorizontal PPT.Four.BoxStokes
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

private abbrev myCorrection (R : FrameMat)
    (h : ∀ p : E, ∃ e, boxComponents R e p≠0) : Components → A :=
  cutoffCorrection R h PolarSchedule.connection

private abbrev mySteps (R : FrameMat)
    (h : ∀ p : E, ∃ e, boxComponents R e p≠0) : List (A×A) :=
  PolarSchedule.steps (myCorrection R h)

private theorem our_even (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (q : A×A) (hq : q∈mySteps R h) : IsEvenClosed q.1 ∧ IsEvenClosed (corrected q) := by
  obtain ⟨e,he⟩ := PolarSchedule.steps_mem (myCorrection R h) q hq
  subst q
  exact cutoff_even_closed R h e

private theorem our_grade (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (p : E) (q : A×A) (hq : q∈mySteps R h) :
    AtGrade p H 2 q.1 ∧ AtGrade p H 1 q.2 ∧ AtGrade p H 2 (corrected q) := by
  obtain ⟨e,he⟩ := PolarSchedule.steps_mem (myCorrection R h) q hq
  subst q
  exact cutoff_grade R h p e

private theorem our_patch (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (p : E) : ∃ q∈mySteps R h, evalAt E L p (corrected q)=0 := by
  obtain ⟨e,he⟩ := cutoff_corrected_zero_at_some R h PolarSchedule.connection p
  let q : A × A := (D (PolarSchedule.connection e),myCorrection R h e)
  have hq : q∈mySteps R h := List.mem_map.mpr ⟨e,PolarSchedule.mem_entries e,rfl⟩
  exact ⟨q,hq,he⟩

private theorem our_face (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (i : Fin 19) (x : Fin 18→ℝ) :
    scalarFlux (gluedPrimitive θL θM θR (mySteps R h))
        (Fin.insertNth (α:=fun _ => ℝ) i (upper i) x) i =
      scalarFlux (gluedPrimitive θL θM θR (mySteps R h))
        (Fin.insertNth (α:=fun _ => ℝ) i (lower i) x) i :=
  PPT.Four.ActualBoundary.actual_scalarFlux_pairs R h i x

private def rawBox (sl : List (A×A)) : A := θL*θM*θR*(sl.map Prod.fst).prod
private def PositiveOnBox (ω : A) : Prop :=
  0 < ∫ x in Set.Icc lower upper, (scalarTop ω).val x

private theorem rawBox_eq (corr : Components→A) : rawBox (PolarSchedule.steps corr) = PolarSchedule.raw corr := rfl

private theorem positive_transport {x y : A} (h : x=y) : PositiveOnBox x → PositiveOnBox y :=
  fun hx => h ▸ hx

private theorem schedule_positive (corr : Components→A) :
    PositiveOnBox (rawBox (PolarSchedule.steps corr)) :=
  @positive_transport (PolarSchedule.raw corr) (rawBox (PolarSchedule.steps corr))
    (rawBox_eq corr).symm (PolarSchedule.actual_positive corr)

private theorem fixed_box
    (sl : List (A×A)) (hs : sl.length=8)
    (he : ∀ q∈sl, IsEvenClosed q.1 ∧ IsEvenClosed (corrected q))
    (hg : ∀ (x : E) q, q∈sl → AtGrade x H 2 q.1 ∧ AtGrade x H 1 q.2
        ∧ AtGrade x H 2 (corrected q))
    (hp : ∀ x : E, ∃ q∈sl, evalAt E L x (corrected q)=0)
    (hf : ∀ (i : Fin 19) (x : Fin 18→ℝ),
      scalarFlux (gluedPrimitive θL θM θR sl)
          (Fin.insertNth (α:=fun _ => ℝ) i (upper i) x) i =
        scalarFlux (gluedPrimitive θL θM θR sl)
          (Fin.insertNth (α:=fun _ => ℝ) i (lower i) x) i)
    (hPos : PositiveOnBox (rawBox sl)) :
    False := by
  exact @box_obstruction θL θM θR
    (thetaSum_odd radialL leftP) (thetaSum_odd radialM midP) (thetaSum_odd radialR rightP)
    sl hs H finrank_H_le theta_derivative_grade he hg hp
    lower upper (fun i => (lower_lt_upper i).le) (fun i x _ => hf i x) hPos

private theorem fixed_schedule
    (corr : Components→A)
    (he : ∀ q∈PolarSchedule.steps corr, IsEvenClosed q.1 ∧ IsEvenClosed (corrected q))
    (hg : ∀ (x : E) q, q∈PolarSchedule.steps corr → AtGrade x H 2 q.1 ∧ AtGrade x H 1 q.2
        ∧ AtGrade x H 2 (corrected q))
    (hp : ∀ x : E, ∃ q∈PolarSchedule.steps corr, evalAt E L x (corrected q)=0)
    (hf : ∀ (i : Fin 19) (x : Fin 18→ℝ),
      scalarFlux (gluedPrimitive θL θM θR (PolarSchedule.steps corr))
          (Fin.insertNth (α:=fun _ => ℝ) i (upper i) x) i =
        scalarFlux (gluedPrimitive θL θM θR (PolarSchedule.steps corr))
          (Fin.insertNth (α:=fun _ => ℝ) i (lower i) x) i) : False := by
  exact @fixed_box (PolarSchedule.steps corr) (PolarSchedule.steps_length corr) he hg hp hf (schedule_positive corr)

private theorem nonzero_impossible (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0) :
    False := by
  exact @fixed_schedule (myCorrection R h) (our_even R h) (our_grade R h) (our_patch R h) (our_face R h)

theorem section_zero (R : FrameMat) :
    ∃ p : PolarIncidence.Parameters, ∀ e, sectionValue R p e=0 := by
  classical
  by_contra hn
  apply nonzero_impossible R
  intro x
  by_contra hz
  exact hn ⟨chart x, fun e => not_ne_iff.mp (not_exists.mp hz e)⟩

theorem ordinaryProductGate : OrdinaryProductGate :=
  ordinary_gate_of_polar_zeros section_zero

end
end PPT.Four.PolarExistence

#print axioms PPT.Four.PolarExistence.section_zero
#print axioms PPT.Four.PolarExistence.ordinaryProductGate


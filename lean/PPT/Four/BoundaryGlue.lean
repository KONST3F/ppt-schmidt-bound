
import PPT.Four.PolarBoundary
import PPT.Four.FaceSafe
import PPT.Four.BoxStokes

/-! Boundary closure of the exact transgression primitive, and the
paired top-flux equality in the ordinary coordinate box. -/
namespace PPT.Four.PolarIncidence

open PPT.Four.AngularCoordinates PPT.Four.FaceCoordinateData
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.ExteriorFace PPT.Four.ExteriorPeriod
open PPT.Four.FaceWedge PPT.Four.ExteriorGrading PPT.Four.BoxStokes
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

private theorem radialData_neg {j k : Fin 19} {a : ℝ} {ω : BoxForms}
    (h : RadialData j k a ω) : RadialData j k a (-ω) := by
  rw [← zero_sub ω]
  exact FaceData.zero.sub h

theorem transgression_radial {j k : Fin 19} {a : ℝ}
    (s : List (BoxForms×BoxForms))
    (h : ∀ q∈s, RadialData j k a q.1 ∧ RadialData j k a q.2) :
    RadialData j k a (transgression s) := by
  induction s with
  | nil => exact FaceData.zero
  | cons p t iht =>
    have hp := h p (List.mem_cons_self ..)
    have ht (q : BoxForms×BoxForms) (hq : q∈t) := h q (List.mem_cons_of_mem _ hq)
    have hprod : RadialData j k a (t.map Prod.fst).prod := by
      apply FaceData.listProd
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact (ht r hr).1
    have hc : RadialData j k a (corrected p) := hp.1.add (radialData_D hp.2)
    exact (radialData_neg (hp.2.mul hprod)).add (hc.mul (iht ht))

theorem gluedPrimitive_radial {j k : Fin 19} {a : ℝ} {θ₁ θ₂ θ₃ : BoxForms}
    (h₁ : RadialData j k a θ₁) (h₂ : RadialData j k a θ₂) (h₃ : RadialData j k a θ₃)
    (s : List (BoxForms×BoxForms))
    (h : ∀ q∈s, RadialData j k a q.1 ∧ RadialData j k a q.2) :
    RadialData j k a (gluedPrimitive θ₁ θ₂ θ₃ s) :=
  radialData_neg (((h₁.mul h₂).mul h₃).mul (transgression_radial s h))

theorem transgression_periodic {v : E}
    (s : List (BoxForms×BoxForms)) (h : ∀ q∈s, EvalPeriodic v q.1 ∧ EvalPeriodic v q.2) :
    EvalPeriodic v (transgression s) := by
  induction s with
  | nil => exact EvalPeriodic.zero
  | cons p t iht =>
    have hp := h p (List.mem_cons_self ..)
    have ht (q : BoxForms×BoxForms) (hq : q∈t) := h q (List.mem_cons_of_mem _ hq)
    have hprod : EvalPeriodic v (t.map Prod.fst).prod := by
      apply EvalPeriodic.list_prod
      intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact (ht r hr).1
    have hc : EvalPeriodic v (corrected p) := hp.1.add (eval_periodic_D hp.2)
    exact ((hp.2.mul hprod).neg).add (hc.mul (iht ht))

theorem gluedPrimitive_periodic {v : E} {θ₁ θ₂ θ₃ : BoxForms}
    (h₁ : EvalPeriodic v θ₁) (h₂ : EvalPeriodic v θ₂) (h₃ : EvalPeriodic v θ₃)
    (s : List (BoxForms×BoxForms)) (h : ∀ q∈s, EvalPeriodic v q.1 ∧ EvalPeriodic v q.2) :
    EvalPeriodic v (gluedPrimitive θ₁ θ₂ θ₃ s) :=
  ((((h₁.mul h₂).mul h₃).mul (transgression_periodic s h)).neg)

private theorem flux_eq_of_pointEval_eq (ω : BoxForms) {x y : E} (j : Fin 19)
    (h : evalAt E L x ω=evalAt E L y ω) : scalarFlux ω x j=scalarFlux ω y j := by
  unfold scalarFlux scalarFace
  change (-1:ℝ)^j.val*(pairSmooth E L (evalWedge (axis ∘ j.succAbove)) ω).val x =
    (-1:ℝ)^j.val*(pairSmooth E L (evalWedge (axis ∘ j.succAbove)) ω).val y
  rw [pairSmooth_eval,pairSmooth_eval,h]

theorem paired_scalarFlux (ω : BoxForms)
    (hp : ∀ i : Fin 19, IsPhase i → EvalPeriodic ((2*Real.pi) • axis i) ω)
    (h₀ : ∀ i : Fin 19, IsRadial i → ∃ k, k≠i ∧ RadialData i k (lower i) ω)
    (h₁ : ∀ i : Fin 19, IsRadial i → ∃ k, k≠i ∧ RadialData i k (upper i) ω)
    (i : Fin 19) (x : Fin 18→ℝ) :
    scalarFlux ω (Fin.insertNth (α:=fun _ => ℝ) i (upper i) x) i =
      scalarFlux ω (Fin.insertNth (α:=fun _ => ℝ) i (lower i) x) i := by
  rcases index_is_phase_or_radial i with hi|hi
  · rw [phase_face_translate hi]
    apply flux_eq_of_pointEval_eq
    exact hp i hi _
  · let p₀ : E := Fin.insertNth (α:=fun _ => ℝ) i (lower i) x
    let p₁ : E := Fin.insertNth (α:=fun _ => ℝ) i (upper i) x
    have hp₀ : p₀ i=lower i := by simp [p₀]
    have hp₁ : p₁ i=upper i := by simp [p₁]
    obtain ⟨k₀,hki₀,hS₀⟩ := h₀ i hi
    obtain ⟨k₁,hki₁,hS₁⟩ := h₁ i hi
    have hs₀ : PPT.Four.FaceSafe.Safe i k₀ p₀ ω := hS₀.safe p₀ hp₀
    have hs₁ : PPT.Four.FaceSafe.Safe i k₁ p₁ ω := hS₁.safe p₁ hp₁
    exact (PPT.Four.FaceSafe.scalarFlux_zero hki₁ hs₁).trans
      (PPT.Four.FaceSafe.scalarFlux_zero hki₀ hs₀).symm

end
end PPT.Four.PolarIncidence


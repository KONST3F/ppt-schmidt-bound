import PPT.Four.Angles
import PPT.Four.IncidenceIndependence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Tactic.Ring

namespace PPT.Four.PolarIncidence
open scoped BigOperators ComplexConjugate
open PPT.Four.Angles

abbrev Factor (n : Nat) := (Fin n → ℝ) × (Fin (n+1) → ℝ)
abbrev Parameters := Factor 3 × Factor 3 × Factor 2

noncomputable def aEquiv : QA ≃ Fin 4 := Fintype.equivOfCardEq (by simp)

noncomputable def uCoords (p : Parameters) (a : Bool) : QA → ℂ :=
  fun i => if a then polar p.2.1.1 p.2.1.2 (aEquiv i) else polar p.1.1 p.1.2 (aEquiv i)

noncomputable def wCoords (p : Parameters) : QB → ℂ
  | none => 0
  | some i => polar p.2.2.1 p.2.2.2 i

noncomputable def sectionValue (R : FrameMat) (q : Parameters) (a : Bool × QB) : ℂ :=
  productCross R (uCoords q a.1) (uCoords q (!a.1)) (wCoords q) a.2

def addFactor {n : Nat} (p : Factor n) (s : ℝ) : Factor n :=
  (p.1,fun j => p.2 j+s)

def shift (p : Parameters) (s t u : ℝ) : Parameters :=
  (addFactor p.1 s,addFactor p.2.1 t,addFactor p.2.2 u)

def phaseSelect (s t : ℝ) (a : Bool) : ℝ := if a then t else s

theorem u_phase (p : Parameters) (s t u : ℝ) (a : Bool) (i : QA) :
    uCoords (shift p s t u) a i = phase (phaseSelect s t a) * uCoords p a i := by
  cases a <;> simp [uCoords,shift,addFactor,phaseSelect,polar_phase_shift]

theorem w_phase (p : Parameters) (s t u : ℝ) (i : QB) :
    wCoords (shift p s t u) i = phase u * wCoords p i := by
  cases i <;> simp [wCoords,shift,addFactor,polar_phase_shift]

theorem productCross_scales (R : FrameMat) (x y : QA → ℂ) (z : QB → ℂ)
    (r s t : ℂ) (j : QB) :
    productCross R (fun i => r*x i) (fun i => s*y i) (fun i => t*z i) j =
      (t*conj r*s)*productCross R x y z j := by
  simp only [productCross,Complex.star_def,map_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem section_phase (R : FrameMat) (p : Parameters) (s t u : ℝ) (a : Bool × QB) :
    sectionValue R (shift p s t u) a =
      (phase u * conj (phase (phaseSelect s t a.1)) *
        phase (phaseSelect s t (!a.1))) * sectionValue R p a := by
  unfold sectionValue
  simp_rw [show uCoords (shift p s t u) a.1 = fun i => _ from funext (u_phase p s t u a.1),
    show uCoords (shift p s t u) (!a.1) = fun i => _ from funext (u_phase p s t u (!a.1)),
    show wCoords (shift p s t u) = fun i => _ from funext (w_phase p s t u)]
  exact productCross_scales _ _ _ _ _ _ _ _

theorem polar_nonzero {n : Nat} (t : Fin n → ℝ) (φ : Fin (n+1) → ℝ) :
    polar t φ ≠ 0 := by
  intro h
  have hh := polar_unit t φ
  simp [h] at hh

theorem uCoords_nonzero (p : Parameters) (a : Bool) : uCoords p a ≠ 0 := by
  cases a
  case false =>
    intro h
    apply polar_nonzero p.1.1 p.1.2
    funext j
    have hh := congrFun h (aEquiv.symm j)
    simpa [uCoords] using hh
  case true =>
    intro h
    apply polar_nonzero p.2.1.1 p.2.1.2
    funext j
    have hh := congrFun h (aEquiv.symm j)
    simpa [uCoords] using hh

theorem wCoords_nonzero (p : Parameters) : wCoords p ≠ 0 := by
  intro h
  apply polar_nonzero p.2.2.1 p.2.2.2
  funext j
  exact congrFun h (some j)

theorem ordinary_gate_of_polar_zeros
    (Hzero : ∀ R : FrameMat, ∃ p : Parameters, ∀ j, sectionValue R p j = 0) :
    OrdinaryProductGate := by
  intro R _ _
  obtain ⟨p,hp⟩ := Hzero R
  refine ⟨uCoords p,wCoords p,uCoords_nonzero p,wCoords_nonzero p,?_⟩
  intro a b hab j
  cases a <;> cases b
  · contradiction
  · exact hp (false,j)
  · exact hp (true,j)
  · contradiction

theorem u_smooth (a : Bool) (i : QA) :
    ContDiff ℝ ⊤ (fun p : Parameters => uCoords p a i) := by
  cases a
  case false => exact (polar_smooth (aEquiv i)).comp contDiff_fst
  case true => exact (polar_smooth (aEquiv i)).comp (contDiff_fst.comp contDiff_snd)

theorem w_smooth (j : QB) :
    ContDiff ℝ ⊤ (fun p : Parameters => wCoords p j) := by
  cases j
  case none => exact contDiff_const
  case some i => exact (polar_smooth i).comp (contDiff_snd.comp contDiff_snd)

theorem section_smooth (R : FrameMat) (e : Bool × QB) :
    ContDiff ℝ ⊤ (fun p : Parameters => sectionValue R p e) := by
  unfold sectionValue productCross
  apply ContDiff.sum
  intro k _
  apply (w_smooth k).mul
  apply ContDiff.sum
  intro u _
  apply (Complex.conjCLE.contDiff.comp (u_smooth _ _)).mul
  apply ContDiff.sum
  intro v _
  exact (u_smooth _ _).mul contDiff_const

theorem normSq_smooth : ContDiff ℝ ⊤ Complex.normSq := by
  change ContDiff ℝ ⊤ (fun z : ℂ => Complex.normSq z)
  simp_rw [Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

noncomputable def sectionMass (R : FrameMat) (p : Parameters) : ℝ :=
  ∑ e : Bool × QB, Complex.normSq (sectionValue R p e)

theorem sectionMass_smooth (R : FrameMat) : ContDiff ℝ ⊤ (sectionMass R) :=
  ContDiff.sum (fun e _ => normSq_smooth.comp (section_smooth R e))

set_option maxHeartbeats 1200000 in
theorem sectionMass_pos {R : FrameMat} {p : Parameters}
    (h : ∃ e, sectionValue R p e ≠ 0) : 0 < sectionMass R p := by
  obtain ⟨e,he⟩ := h
  unfold sectionMass
  apply Finset.sum_pos' (f := fun e : Bool × QB => Complex.normSq (sectionValue R p e))
  · intro j _
    exact Complex.normSq_nonneg _
  · exact ⟨e,Finset.mem_univ _,Complex.normSq_pos.mpr he⟩

noncomputable def relMass (R : FrameMat) (p : Parameters) (e : Bool × QB) : ℝ :=
  Complex.normSq (sectionValue R p e) / sectionMass R p

theorem relMass_smooth (R : FrameMat) (h : ∀ p, ∃ e, sectionValue R p e ≠ 0)
    (e : Bool × QB) : ContDiff ℝ ⊤ (fun p => relMass R p e) :=
  (normSq_smooth.comp (section_smooth R e)).div (sectionMass_smooth R)
    (fun p => (sectionMass_pos (h p)).ne')

theorem relMass_sum {R : FrameMat} {p : Parameters}
    (h : ∃ e, sectionValue R p e ≠ 0) : (∑ e, relMass R p e) = 1 := by
  unfold relMass
  rw [← Finset.sum_div]
  exact div_self (sectionMass_pos h).ne'

theorem largest_relMass {R : FrameMat} {p : Parameters} (h : ∃ e, sectionValue R p e ≠ 0) :
    ∃ e, (1:ℝ)/8 ≤ relMass R p e := by
  have hc : Fintype.card (Bool × QB) = 8 := by simp
  have hh : (∑ _ : Bool × QB, (1:ℝ)/8) ≤ ∑ e, relMass R p e := by
    rw [relMass_sum h]
    simp [hc]
  obtain ⟨e,_,he⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh
  exact ⟨e,he⟩

theorem relMass_invariant (R : FrameMat) (p : Parameters) (s t u : ℝ) (e : Bool × QB) :
    relMass R (shift p s t u) e = relMass R p e := by
  have hh (e' : Bool × QB) :
      Complex.normSq (sectionValue R (shift p s t u) e') =
        Complex.normSq (sectionValue R p e') := by
    simp only [section_phase,Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_conj,
      norm_phase,one_mul]
  simp only [relMass,sectionMass,hh]

end PPT.Four.PolarIncidence

import PPT.RankSplit.TwoByThreeNormalize
import PPT.Low.Normalized
import PPT.Low.TwoContract
import Mathlib.Tactic.FinCases

/-! Assemble concrete rank reduction and the normalized qubit–qutrit
calculation. The singular upper-pivot step is explicitly isolated. -/
namespace PPT.RankSplit
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

abbrev Mat23 := CMat (Fin 2 × Fin 3)
abbrev Mat3 := CMat (Fin 3)

abbrev Disjunction23 (R : Mat23) : Prop :=
  R.rank≤3 ∨ (pt R).rank≤3 ∨ (R.rank=4 ∧ (pt R).rank=4)

def Singular23 : Prop := ∀ A B C : Mat3, IsPhysicalPPT (qubitBlock A B C) →
  A.det=0 → PPT.SchmidtLE 1 (qubitBlock A B C)

theorem block_decompose23 (R : Mat23) (hR : R.IsHermitian) :
    ∃ A B C : Mat3, R=qubitBlock A B C := by
  refine ⟨sliceMat R 0 0,sliceMat R 1 0,sliceMat R 1 1,?_⟩
  ext ⟨i,p⟩ ⟨j,q⟩
  have E : star (R (1,q) (0,p))=R (0,p) (1,q) := congrFun (congrFun hR (0,p)) (1,q)
  fin_cases i <;> fin_cases j <;> simp [qubitBlock,sliceMat,E]

theorem nonsingular_qubit_qutrit_end_leaf {A B C : Mat3}
    (h : IsPhysicalPPT (qubitBlock A B C)) (hA : A.det≠0) (hr : Disjunction23 (qubitBlock A B C)) :
    PPT.SchmidtLE 1 (qubitBlock A B C) := by
  obtain ⟨B',C',hp,rankP,rankG,transport⟩ := normalize_nonsingular_qubitBlock h hA
  apply (transport 1).mp
  have t : Disjunction23 (qubitBlock 1 B' C') := by
    change (qubitBlock 1 B' C').rank≤3 ∨ (pt (qubitBlock 1 B' C')).rank≤3 ∨
      ((qubitBlock 1 B' C').rank=4 ∧ (pt (qubitBlock 1 B' C')).rank=4)
    rwa [rankP,rankG]
  exact PPT.Low.Normalized.normalized_qubit_qutrit_terminal B' C' hp.1 hp.2 t

theorem qubit_qutrit_with_singular_gate (singular : Singular23) (R : Mat23) (hR : IsPhysicalPPT R) :
    PPT.SchmidtLE 1 R := by
  refine reduce_birank (fun M => PPT.SchmidtLE 1 M) ?_ ?_ R hR
  · intro l u w hw hu lp up
    exact PPT.Low.Normalized.schmidt_add (PPT.Low.schmidt_real_scale lp hw)
      (PPT.Low.schmidt_real_scale up (sub_nonneg.mpr hu))
  · intro M hp ht
    obtain ⟨A,B,C,e⟩ := block_decompose23 M hp.1.isHermitian
    rw [e] at hp ht ⊢
    by_cases hA : A.det=0
    · exact singular A B C hp hA
    · exact nonsingular_qubit_qutrit_end_leaf hp hA
        (classify_low_birank_2x3 (by simpa [Fintype.card_prod] using ht))

theorem low_rect_three_with_singular_gate (singular : Singular23) : PPT.EndToEnd.LowRect ℂ 3 := by
  intro R hR
  let M : Mat23 := PPT.Low.reindexBoth PPT.Low.rf (id : Fin 3→Fin 3) R
  have hM : PPT.IsPPT M := PPT.Low.reindexBoth_ppt PPT.Low.rf (id : Fin 3→Fin 3) hR
  have H := qubit_qutrit_with_singular_gate singular M ((PPT.Concrete.ppt_iff_posSemidef M).mp hM)
  have S := PPT.Low.reindexBoth_schmidt PPT.Low.rb (id : Fin 3→Fin 3) H
  have e : PPT.Low.reindexBoth PPT.Low.rb (id : Fin 3→Fin 3) M = R := by
    have g (b : Bool) : PPT.Low.rf (PPT.Low.rb b)=b := by cases b <;> decide
    funext i j
    simp only [M,PPT.Low.reindexBoth_apply,g,id_eq]
  rw [e] at S
  exact PPT.EndToEnd.rank_one_is_separable S

theorem three_region_with_singular_gate (singular : Singular23) : PPT.EndToEnd.Goal ℂ 3 :=
  PPT.EndToEnd.three_from_rect (low_rect_three_with_singular_gate singular)

end
end PPT.RankSplit

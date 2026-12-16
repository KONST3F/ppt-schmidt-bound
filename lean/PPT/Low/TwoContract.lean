import PPT.Low.QubitClosed
import PPT.Concrete.RankBridge
import PPT.EndToEnd.Coverage

/-! Independent ordinary-rank and rectangular-specialization checks for d=2. -/
namespace PPT.EndToEnd
open PPT.Low Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

abbrev C2 := Fin 2 × Fin 2
abbrev M2 := Matrix C2 C2 ℂ

def ptTwo (ρ : M2) : M2 := fun i j => ρ (j.1,i.2) (i.1,j.2)

def ordinarySNOne (ρ : M2) : Prop :=
  ∃ (s : Nat) (v : Fin s → C2 → ℂ),
    (∀ p q, ρ p q = ∑ t : Fin s, v t p * star (v t q)) ∧
    ∀ t, Matrix.rank ((fun i j => v t (i,j)) : Matrix (Fin 2) (Fin 2) ℂ) ≤ 1

theorem exact_ppt2 (ρ : M2) (hρ : ρ.PosSemidef) (hΓ : (ptTwo ρ).PosSemidef) :
    ordinarySNOne ρ := by
  have h := ppt_two_by_two ρ hρ hΓ
  exact (PPT.Concrete.schmidtNumberLE_iff_rank_ensemble 1 ρ).mp h

theorem concrete_two_region : Goal ℂ 2 := finTwo_ppt_schmidt

theorem rank_one_is_separable {A B : Type} {S : PPT.State A B ℂ} (h : PPT.SchmidtLE 1 S) :
    PPT.Separable S := by
  obtain ⟨I,F,X,hX,hR⟩ := h
  refine ⟨I,F,X,hX,fun t => ?_⟩
  obtain ⟨a,b,he⟩ := hR t
  refine ⟨a 0,b 0,fun i j => ?_⟩
  simpa only [sigma,add_zero] using he i j

theorem concrete_two_rectangle : LowRect ℂ 2 := by
  intro ρ hp
  have H := reindexBoth_ppt rf (id : Fin 2 → Fin 2) hp
  have S := finTwo_ppt_schmidt _ H
  have R := reindexBoth_schmidt rb (id : Fin 2 → Fin 2) S
  have E : reindexBoth rb (id : Fin 2 → Fin 2) (reindexBoth rf (id : Fin 2 → Fin 2) ρ) = ρ := by
    have e (b : Bool) : rf (rb b)=b := by cases b <;> decide
    funext i j
    simp only [reindexBoth_apply,e,id_eq]
  rw [E] at R
  exact rank_one_is_separable R

end
end PPT.EndToEnd

import PPT.RankSplit.TwoByThreeAssemble
import PPT.Low.SingularUpper

/-! Concrete 2×3 separability and the full d=3 square Schmidt threshold. -/
namespace PPT.EndToEnd
open scoped BigOperators ComplexOrder

theorem concrete_two_by_three : LowRect ℂ 3 :=
  PPT.RankSplit.low_rect_three_with_singular_gate PPT.Low.SingularUpper.singular23_closed

theorem concrete_three_region : Goal ℂ 3 := three_from_rect concrete_two_by_three

theorem exact_ppt2x3 (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (hρ : ρ.PosSemidef) (hΓ : (PPT.Concrete.partialTranspose ρ).PosSemidef) :
    ∃ (s : Nat) (v : Fin s → Fin 2 × Fin 3 → ℂ),
      (∀ p q, ρ p q = ∑ t : Fin s, v t p * star (v t q)) ∧
      ∀ t, Matrix.rank ((fun i j => v t (i,j)) : Matrix (Fin 2) (Fin 3) ℂ) ≤ 1 :=
  (PPT.Concrete.schmidtNumberLE_iff_rank_ensemble 1 ρ).mp
    (PPT.RankSplit.qubit_qutrit_with_singular_gate PPT.Low.SingularUpper.singular23_closed ρ ⟨hρ,hΓ⟩)

theorem exact_ppt3 (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hρ : ρ.PosSemidef) (hΓ : (PPT.Concrete.partialTranspose ρ).PosSemidef) :
    ∃ (s : Nat) (v : Fin s → Fin 3 × Fin 3 → ℂ),
      (∀ p q, ρ p q = ∑ t : Fin s, v t p * star (v t q)) ∧
      ∀ t, Matrix.rank ((fun i j => v t (i,j)) : Matrix (Fin 3) (Fin 3) ℂ) ≤ 2 :=
  (PPT.Concrete.schmidtNumberLE_iff_rank_ensemble 2 ρ).mp
    (concrete_three_region ρ ((PPT.Concrete.ppt_iff_posSemidef ρ).mpr ⟨hρ,hΓ⟩))

end PPT.EndToEnd

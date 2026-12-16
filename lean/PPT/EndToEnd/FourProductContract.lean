import PPT.EndToEnd.FourContract
import PPT.Four.IncidenceIndependence

namespace PPT.EndToEnd
open scoped BigOperators ComplexOrder

/-- The only remaining premise is existence of nonzero product vectors for
the two explicitly stated conjugated incidence equations. Independence,
coordinate extension, Schur elimination, and the PSD boundary are proved. -/
theorem four_region_from_product_incidence (geometry : PPT.Four.OrdinaryProductGate) : Goal ℂ 4 :=
  four_region_from_geometry (PPT.Four.common_product_implies_frame
    (PPT.Four.ordinary_product_implies_linear_independence geometry))

theorem exact_ppt4_with_incidence (geometry : PPT.Four.OrdinaryProductGate)
    (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (hρ : ρ.PosSemidef) (hΓ : (PPT.Concrete.partialTranspose ρ).PosSemidef) :
    ∃ (s : Nat) (v : Fin s → Fin 4 × Fin 4 → ℂ),
      (∀ p q, ρ p q = ∑ t : Fin s, v t p * star (v t q)) ∧
      ∀ t, Matrix.rank ((fun i j => v t (i,j)) : Matrix (Fin 4) (Fin 4) ℂ) ≤ 3 :=
  (PPT.Concrete.schmidtNumberLE_iff_rank_ensemble 3 ρ).mp
    (four_region_from_product_incidence geometry ρ ((PPT.Concrete.ppt_iff_posSemidef ρ).mpr ⟨hρ,hΓ⟩))

end PPT.EndToEnd

import PPT.EndToEnd.FourProductContract
import PPT.EndToEnd.NormalizedBridge
import PPT.Concrete.FiniteTheorem
import PPT.Concrete.NormalizedMixed
import PPT.Concrete.FiveFinal
import PPT.Four.PolarExistence

/-! The homogeneous square PPT Schmidt-number bound over the ordinary
complex numbers; zero and singular matrices require no exceptions. -/
namespace PPT.EndToEnd

open scoped ComplexOrder BigOperators ComplexConjugate

private theorem all_regions : FullGoal ℂ :=
  assemble_regions {
    two := concrete_two_region
    three := concrete_three_region
    four := four_region_from_product_incidence PPT.Four.PolarExistence.ordinaryProductGate
    five := region_from_normalized_contradiction (by decide)
      PPT.Concrete.NormalizedPencil.impossible_five
    finite := fun _ h₆ h₃₁ =>
      region_from_normalized_contradiction (by omega) (fun P => P.no_finite h₆ h₃₁)
    large := fun _ h₃₂ =>
      region_from_normalized_contradiction (by omega) (fun P => P.large_impossible h₃₂)
  }

/-- A positive semidefinite complex matrix with positive first-party
partial transpose has a finite rank-≤d−1 Schmidt ensemble. -/
theorem ppt_schmidt_le_pred {d : Nat} (hd : 2 ≤ d)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hΓ : (PPT.Concrete.partialTranspose ρ).PosSemidef) :
    PPT.Concrete.SchmidtNumberLE (d-1) ρ :=
  all_regions d hd ρ ((PPT.Concrete.ppt_iff_posSemidef ρ).mpr ⟨hρ,hΓ⟩)

end PPT.EndToEnd

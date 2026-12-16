import PPT.Concrete.FiveTail
import PPT.Concrete.FiveSpectralAssembly
import PPT.Concrete.FiveHead
import PPT.Five.VerifiedScalar

/-! The three measured witnesses for a dimension-five normalized pencil
feed the exact scalar exclusion. -/
namespace PPT.Concrete
open scoped ComplexOrder BigOperators ComplexConjugate

noncomputable section
namespace FiveParameters
variable {P : NormalizedPencil 5}

theorem spectral_witness5 (S : FiveParameters P) (hv : S.v=1) : PPT.Five.SpectralWitness5 (hv ▸ S.controls) := by
  obtain ⟨hh,hhd⟩ := S.measured_head5 hv
  exact S.spectral_witness5_from_actual hv _ hh hhd S.ordinary_tail S.ordinary_mixed_bound

end FiveParameters

theorem NormalizedPencil.impossible_five (P : NormalizedPencil 5) : False := by
  obtain ⟨S⟩ := P.hasFiveParameters
  exact PPT.Five.exclusion_odd_signs S.controls S.vp
    S.spectral_witness5

#print axioms FiveParameters.spectral_witness5
#print axioms NormalizedPencil.impossible_five
end
end PPT.Concrete


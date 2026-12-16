import PPT.Low.QubitBellBridge
import PPT.Low.QubitFiltering

/-! Concrete two-qubit criterion at every strictly positive identity shift. -/
namespace PPT.Low
open Matrix
open scoped BigOperators Kronecker ComplexOrder ComplexConjugate

noncomputable section

set_option maxHeartbeats 650000 in
theorem qubit_regularized_schmidt (ρ : PairMat) (hρ : PPT.IsPPT ρ) (ε : ℝ) (he : 0<ε) :
    PPT.SchmidtLE 1 (ρ+(ε:ℂ) • (1:PairMat)) := by
  let A : PairMat := ρ+(ε:ℂ) • (1:PairMat)
  have hA : PPT.IsPPT A := shifted_pair_ppt hρ he.le
  have pA := ((PPT.Concrete.ppt_iff_posSemidef A).mp hA).1
  have hn := squarePair_quadratic_nonneg ((PPT.Concrete.ppt_iff_posSemidef ρ).mp hρ).1
  obtain ⟨p,h₁,h₂,hm⟩ := pos_shift_filter_minimum ρ hn ε he
  have hM : Aᴴ=A := pA.isHermitian
  have nA := squarePair_quadratic_nonneg pA
  have left := min_gives_scalar_marginal A hM nA false h₁ h₂ hm
  have right := min_gives_scalar_marginal A hM nA true h₁ h₂ hm
  have wA : (filtered A p)ᴴ=filtered A p := gramPair_hermitian (triangular p.1) (triangular p.2) hM
  obtain ⟨U,V,hU,hV,hs⟩ := locally_balanced_ppt_separable (filtered A p) wA ⟨_,left⟩ ⟨_,right⟩
  have F : localRotate (filtered A p) U V = applyPair Uᴴ Vᴴ (applyPair (triangular p.1) (triangular p.2) A) := by
    simp only [localRotate,filtered,inputFilter,applyPair,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose]
  rw [F] at hs
  have hS := PPT.sep_schmidt (hs (applyPair_ppt Uᴴ Vᴴ (applyPair_ppt (triangular p.1) (triangular p.2) hA)))
  have g := applyPair_schmidt U V hS
  rw [applyPair_undo hU.1 hV.1] at g
  have hS' := applyPair_schmidt (triangularInverse p.1) (triangularInverse p.2) g
  rwa [applyPair_undo (triangular_inverse h₁).1 (triangular_inverse h₂).1] at hS'

end
end PPT.Low

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import PPT.EndToEnd.Main
import PPT.Concrete.RankBridge

/-!
Run only when the concrete end-to-end entry point exists.
The assertion uses independent matrix-language definitions to prevent
a vacuous theorem caused by an incorrect internal predicate alias.
-/

open scoped BigOperators ComplexOrder ComplexConjugate
namespace EndToEndIndependentAudit

noncomputable section

abbrev M (d : Nat) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

def gamma (A : M d) : M d := fun p q => A (q.1,p.2) (p.1,q.2)

def SNAtMost (r : Nat) (A : M d) : Prop :=
  ∃ (s : Nat) (v : Fin s → Fin d × Fin d → ℂ),
    (∀ p q, A p q = ∑ t : Fin s, v t p * star (v t q)) ∧
    ∀ t, Matrix.rank ((fun i j => v t (i,j)) : Matrix (Fin d) (Fin d) ℂ) ≤ r

/-- This must elaborate without extra axioms, classes or theorem hypotheses. -/
theorem exact_published_spec {d : Nat} (hd : 2 ≤ d) (A : M d)
    (hA : A.PosSemidef) (hG : (gamma A).PosSemidef) : SNAtMost (d-1) A := by
  have h : PPT.Concrete.SchmidtNumberLE (d-1) A :=
    PPT.EndToEnd.ppt_schmidt_le_pred hd A hA hG
  exact (PPT.Concrete.schmidtNumberLE_iff_rank_ensemble (d-1) A).mp h


end
end EndToEndIndependentAudit

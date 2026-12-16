import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing

open scoped BigOperators
open Function Finset

namespace PPT.Four.Horizontal
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Horizontal forms of degree above the quotient dimension vanish.
The argument substitutes a quotient-linear dependence into one slot. -/
theorem vanishes_above_quotient_dim [Module.Finite ℝ E]
    {ι : Type*} [Fintype ι] (K : Submodule ℝ E)
    (F : E [⋀^ι]→ₗ[ℝ] ℝ)
    (hF : ∀ (v : ι → E) (i : ι), v i ∈ K → F v = 0)
    (hDim : Module.finrank ℝ (E ⧸ K) < Fintype.card ι) :
    F = 0 := by
  classical
  ext v
  change F v = 0
  have dep : ¬ LinearIndependent ℝ (fun i => K.mkQ (v i)) := by
    intro hi
    exact (not_le_of_gt hDim) hi.fintype_card_le_finrank
  obtain ⟨s,g,hg,i,hi,hgi⟩ := not_linearIndependent_iff.mp dep
  let z := ∑ j ∈ s, g j • v j
  have hz : z ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    rw [← Submodule.mkQ_apply]
    simpa only [z,map_sum,map_smul] using hg
  have hgi' : g i • v i = z - ∑ j ∈ s.erase i, g j • v j := by
    exact eq_sub_iff_add_eq.mpr (Finset.add_sum_erase s (fun j => g j • v j) hi)
  have hVal : F (Function.update v i (g i • v i)) = 0 := by
    rw [hgi',F.map_update_sub]
    have h₁ : F (Function.update v i z) = 0 := hF _ i (by simpa using hz)
    have h₂ : F (Function.update v i (∑ j ∈ s.erase i, g j • v j)) = 0 := by
      rw [F.map_update_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hne := (Finset.mem_erase.mp hj).1
      rw [F.map_update_smul,F.map_update_self _ hne.symm,smul_zero]
    rw [h₁,h₂,sub_self]
  rw [F.map_update_smul,Function.update_eq_self,smul_eq_zero] at hVal
  exact hVal.resolve_left hgi

theorem independent_of_vertical_duals {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → E) (θ : ι → E →ₗ[ℝ] ℝ)
    (h : ∀ i j, θ i (V j) = if i=j then 1 else 0) :
    LinearIndependent ℝ V := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hi := congrArg (θ i) hc
  simp only [map_sum,map_smul,map_zero,h,smul_eq_mul] at hi
  simpa [mul_ite] using hi

theorem quotient_dim_le_of_vertical {ι : Type*} [Fintype ι] [Module.Finite ℝ E]
    (K : Submodule ℝ E) (V : ι → E) (hV : LinearIndependent ℝ V)
    (hVK : ∀ i, V i ∈ K) :
    Module.finrank ℝ (E ⧸ K) + Fintype.card ι ≤ Module.finrank ℝ E := by
  let v : ι → K := fun i => ⟨V i, hVK i⟩
  have hv : LinearIndependent ℝ v := hV.of_comp K.subtype
  have hCard := hv.fintype_card_le_finrank
  have hDim := K.finrank_quotient_add_finrank
  omega

end PPT.Four.Horizontal


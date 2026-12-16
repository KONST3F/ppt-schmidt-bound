import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compact finite-dimensional convex hulls

Carathéodory bounds the number of columns. A finite standard simplex
and finitely many copies of the compact atomic set then parametrize
the whole hull, not merely a dense subset.
-/

namespace PPT.Concrete

open Set
open scoped BigOperators

noncomputable section

private theorem finiteSum_pad {I J M : Type} [Fintype I] [Fintype J] [AddCommMonoid M]
    (e : I ↪ J) (f : J → M) (h0 : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  calc
    ∑ j, f j = ∑ j ∈ Finset.univ.map e, f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply h0 j
      rintro ⟨i, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    _ = ∑ i, f (e i) := by rw [Finset.sum_map]

theorem convexHull_compact {E : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    let N := Module.finrank ℝ E + 1
    let simplex : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    let domain : Set ((Fin N → ℝ) × (Fin N → E)) :=
      simplex ×ˢ {z | ∀ i, z i ∈ S}
    let f : ((Fin N → ℝ) × (Fin N → E)) → E := fun x => ∑ i, x.1 i • x.2 i
    have hcS : IsCompact simplex := by
      have hclosed : IsClosed simplex := by
        have hnn : IsClosed {w : Fin N → ℝ | ∀ i, 0 ≤ w i} := by
          have hh (i : Fin N) : IsClosed {w : Fin N → ℝ | 0 ≤ w i} :=
            isClosed_le continuous_const (continuous_apply i)
          simpa only [Set.ofPred_forall] using isClosed_iInter hh
        exact hnn.inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
      have hbox : IsCompact {w : Fin N → ℝ | ∀ i, w i ∈ Set.Icc 0 1} :=
        isCompact_pi_infinite fun _ => isCompact_Icc
      apply hbox.of_isClosed_subset hclosed
      intro w hw i
      have h := Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)
      exact ⟨hw.1 i,h.trans_eq hw.2⟩
    have hc : IsCompact domain := hcS.prod (isCompact_pi_infinite fun _ => hS)
    have hf : Continuous f := by unfold f; fun_prop
    have he : f '' domain = convexHull ℝ S := by
      ext x
      constructor
      · rintro ⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩
        exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 hz rfl
      · intro hx
        obtain ⟨I,_,z,w,hz,hi,hw,ht,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
        have hn : Fintype.card I ≤ N :=
          hi.card_le_finrank_succ.trans (Nat.add_le_add_right ((vectorSpan ℝ (Set.range z)).finrank_le) 1)
        let e : I ↪ Fin N := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hn)
        let W := Function.extend e w (fun _ => 0)
        let Z := Function.extend e z (fun _ => p)
        have hW (i : I) : W (e i) = w i := e.injective.extend_apply _ _ _
        have hZ (i : I) : Z (e i) = z i := e.injective.extend_apply _ _ _
        have hw0 (j : Fin N) (hj : j ∉ Set.range e) : W j = 0 :=
          Function.extend_apply' _ _ _ hj
        have hz0 (j : Fin N) (hj : j ∉ Set.range e) : Z j = p :=
          Function.extend_apply' _ _ _ hj
        have hWn (j : Fin N) : 0 ≤ W j := by
          by_cases hj : j ∈ Set.range e
          · obtain ⟨i,rfl⟩ := hj
            rw [hW]
            exact (hw i).le
          · rw [hw0 j hj]
        have hZn (j : Fin N) : Z j ∈ S := by
          by_cases hj : j ∈ Set.range e
          · obtain ⟨i,rfl⟩ := hj
            rw [hZ]
            exact hz ⟨i,rfl⟩
          · rwa [hz0 j hj]
        have hWsum : ∑ j, W j = 1 := by
          rw [finiteSum_pad e W hw0]
          simpa only [hW] using ht
        refine ⟨(W,Z),⟨⟨hWn,hWsum⟩,hZn⟩,?_⟩
        change ∑ j, W j • Z j = x
        rw [finiteSum_pad e (fun j => W j • Z j) (fun j hj => by rw [hw0 j hj, zero_smul])]
        simpa only [hW,hZ] using hx
    rw [← he]
    exact hc.image hf
  · have hs' : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    simp [hs']

end
end PPT.Concrete


import PPT.Concrete.Matrices
import Mathlib.LinearAlgebra.Dimension.Free

/-! Conversion between finite product decompositions and ordinary rank bounds. -/
namespace PPT.Concrete
open Matrix
open scoped BigOperators
noncomputable section

variable {A B I J M : Type} {r : Nat}

theorem sum_pad [Fintype I] [Fintype J] [AddCommMonoid M]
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

theorem matrix_rank_factor [Fintype A] [Fintype B] (T : Matrix A B ℂ) :
    ∃ (L : Matrix A (Fin T.rank) ℂ) (R : Matrix (Fin T.rank) B ℂ), T = L * R := by
  classical
  let W := LinearMap.range T.mulVecLin
  let b : Module.Basis (Fin T.rank) ℂ W := Module.finBasis ℂ W
  let g (j : B) : W := T.mulVecLin.rangeRestrict (Pi.single j (1:ℂ))
  let L : Matrix A (Fin T.rank) ℂ := fun i t => (b t : A → ℂ) i
  let R : Matrix (Fin T.rank) B ℂ := fun t j => b.repr (g j) t
  refine ⟨L, R, ?_⟩
  ext i j
  change T i j = ∑ t : Fin T.rank, (b t : A → ℂ) i * b.repr (g j) t
  let ev : W →ₗ[ℂ] ℂ := (LinearMap.proj i).comp W.subtype
  have h := congrArg ev (b.sum_repr (g j))
  simp only [map_sum, map_smul] at h
  have he (t : Fin T.rank) : ev (b t) = (b t : A → ℂ) i := rfl
  have hg : ev (g j) = T i j := by
    change (T.mulVecLin (Pi.single j 1)) i = T i j
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  simpa only [he, hg, smul_eq_mul, mul_comm] using h.symm

theorem rankLE_of_matrix_rank [Fintype A] [Fintype B] {x : A × B → ℂ}
    (h : (coefficients x).rank ≤ r) : PPT.RankLE r x := by
  classical
  let T := coefficients x
  obtain ⟨L,R,hLR⟩ := matrix_rank_factor T
  let e : Fin T.rank ↪ Fin r := Fin.castLEEmb h
  let L' : Matrix A (Fin r) ℂ := fun i => Function.extend e (L i) (fun _ => 0)
  let R' : Matrix (Fin r) B ℂ := Function.extend e R (fun _ _ => 0)
  have heL (i : A) (t : Fin T.rank) : L' i (e t) = L i t := e.injective.extend_apply _ _ _
  have heR (t : Fin T.rank) : R' (e t) = R t := e.injective.extend_apply _ _ _
  refine (rankLE_iff_factor x).mpr ⟨L',R',?_⟩
  ext i j
  change T i j = ∑ t : Fin r, L' i t * R' t j
  rw [sum_pad e (fun t => L' i t * R' t j) (fun t ht => by
    have hz : L' i t = 0 := Function.extend_apply' _ _ _ ht
    rw [hz, zero_mul])]
  simp only [heL, heR]
  exact congrFun (congrFun hLR i) j

theorem rankLE_iff_matrix_rank [Fintype A] [Fintype B] {x : A × B → ℂ} :
    PPT.RankLE r x ↔ (coefficients x).rank ≤ r :=
  ⟨rankLE_matrix_rank, rankLE_of_matrix_rank⟩

theorem schmidtNumberLE_iff_rank_ensemble [Fintype A] [Fintype B]
    (r : Nat) (ρ : Matrix (A × B) (A × B) ℂ) :
    SchmidtNumberLE r ρ ↔ ∃ (s : Nat) (v : Fin s → A × B → ℂ),
      (∀ p q, ρ p q = ∑ t : Fin s, v t p * star (v t q)) ∧
      ∀ t, Matrix.rank ((fun i j => v t (i,j)) : Matrix A B ℂ) ≤ r := by
  constructor
  · intro h
    obtain ⟨s,G,hG,hr⟩ := schmidt_ensemble h
    refine ⟨s,fun t i => G i t, fun i j => ?_, hr⟩
    rw [← hG, Matrix.mul_apply]
    rfl
  · rintro ⟨s,v,hv,hr⟩
    refine ⟨Fin s, PPT.Frame.fin s, fun i t => v t i, fun p q => ?_,
      fun t => rankLE_of_matrix_rank (hr t)⟩
    exact (ip_fin _ _).trans (hv p q).symm

end
end PPT.Concrete


import PPT.Concrete.Frames
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Ordinary positive semidefinite states and rank-bounded ensembles. -/

namespace PPT.Concrete

open scoped ComplexOrder ComplexConjugate BigOperators
open Matrix
noncomputable section
variable {A B I : Type} {n r : Nat}

theorem posSemidef_has_gram [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) : ∃ G : Matrix I I ℂ, G * Gᴴ = ρ := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix I I ℂ := U
  let g : I → ℂ := fun i => (Real.sqrt (hρ.isHermitian.eigenvalues i) : ℂ)
  let D := Matrix.diagonal g
  have hd : Dᴴ = D := by
    change (Matrix.diagonal g)ᴴ = Matrix.diagonal g
    simp [Matrix.diagonal_conjTranspose, g]
  have hD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) := by
    rw [show D = Matrix.diagonal g from rfl, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (Real.sqrt (hρ.isHermitian.eigenvalues i) : ℂ) *
      (Real.sqrt (hρ.isHermitian.eigenvalues i) : ℂ) = (hρ.isHermitian.eigenvalues i : ℂ)
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hρ.eigenvalues_nonneg i)]
  refine ⟨V * D, ?_⟩
  calc
    (V * D) * (V * D)ᴴ = V * (D * D) * Vᴴ := by
      rw [Matrix.conjTranspose_mul, hd]
      simp only [mul_assoc]
    _ = ρ := by
      rw [hD]
      exact hρ.isHermitian.spectral_theorem.symm

/-- The development's positivity predicate is exactly the conventional complex PSD predicate. -/
theorem positive_iff_posSemidef [Fintype A] [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) :
    PPT.Positive ρ ↔ ρ.PosSemidef := by
  classical
  constructor
  · intro ⟨I, F, X, hX⟩
    obtain ⟨G, rfl⟩ := gram_explicit F X ρ hX
    exact Matrix.posSemidef_self_mul_conjTranspose G
  · intro hρ
    obtain ⟨G, rfl⟩ := posSemidef_has_gram hρ
    refine ⟨A × B, frameOfFintype _, G, fun i j => ?_⟩
    rw [ip_fintype, Matrix.mul_apply]
    rfl

theorem ppt_iff_posSemidef [Fintype A] [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) :
    PPT.IsPPT ρ ↔ ρ.PosSemidef ∧ (partialTranspose ρ).PosSemidef :=
  and_congr (positive_iff_posSemidef ρ) (positive_iff_posSemidef (partialTranspose ρ))

theorem rankLE_matrix_rank [Fintype A] [Fintype B] {x : A × B → ℂ}
    (h : PPT.RankLE r x) : (coefficients x).rank ≤ r := by
  obtain ⟨L, R, e⟩ := (rankLE_iff_factor x).mp h
  rw [e]
  have h₁ : (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
  have h₂ : L.rank ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width L
  exact h₁.trans (h₂.trans_eq (Fintype.card_fin r))

theorem rankLE_pred_iff_det_zero (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    PPT.RankLE n (fun p => M p.1 p.2) ↔ M.det = 0 := by
  constructor
  · intro hr
    have hr' := rankLE_matrix_rank (x := fun p : Fin (n+1) × Fin (n+1) => M p.1 p.2) hr
    change M.rank ≤ n at hr'
    by_contra ht
    have hm : M.rank = n+1 := (Matrix.rank_of_det_ne_zero ht).trans (Fintype.card_fin _)
    omega
  · intro hd
    obtain ⟨v, hne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hvn : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    refine PPT.Singular.kernel_rank M v hvn fun i => ?_
    rw [sigma_sum]
    exact congrFun hv i

/-- In particular, the certified predicate supplies a conventional rank-bound
finite Gram ensemble, with one column for each occurrence in a frame. -/
theorem schmidt_ensemble [Fintype A] [Fintype B] {ρ : Matrix (A × B) (A × B) ℂ}
    (h : SchmidtNumberLE r ρ) :
    ∃ (m : Nat) (G : Matrix (A × B) (Fin m) ℂ), G * Gᴴ = ρ ∧
      ∀ i, (coefficients (fun j => G j i)).rank ≤ r := by
  obtain ⟨I, F, X, hX, hR⟩ := h
  let G : Matrix (A × B) (Fin F.items.length) ℂ := fun i t => X i (F.items.get t)
  refine ⟨F.items.length, G, ?_, fun i => rankLE_matrix_rank (hR _ )⟩
  ext i j
  rw [← hX i j, ip_occurrences, Matrix.mul_apply]
  rfl

end
end PPT.Concrete


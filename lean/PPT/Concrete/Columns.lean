import PPT.Concrete.Index

/-! Ordinary Gram columns, the rank-two filter, and evanescent probe coordinates. -/
namespace PPT.Concrete
open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker
noncomputable section

variable {m n : Nat}

def pickedColumn (X : Matrix (PairDim n) (PairDim n) ℂ) (j : PairDim n) :
    Matrix (Fin n) (Fin n) ℂ := coefficients (X.col j)

theorem density_columns (X : Matrix (PairDim n) (PairDim n) ℂ)
    (e : Option (Fin m) ≃ PairDim n) :
    PPT.Trace.density (PPT.Frame.fin m).opt.items (fun t => pickedColumn X (e t)) = X * Xᴴ := by
  ext i j
  unfold PPT.Trace.density
  rw [total_option_fin, Matrix.mul_apply]
  simp only [pickedColumn, coefficients, Matrix.col_apply, bar_complex, Matrix.conjTranspose_apply]
  exact Equiv.sum_comp e (fun t => X i t * star (X j t))

theorem coefficients_combination (X : Matrix (PairDim n) (PairDim n) ℂ)
    (e : Option (Fin m) ≃ PairDim n) (u : Option (Fin m) → ℂ) :
    coefficients (X *ᵥ (u ∘ e.symm)) =
      u none • pickedColumn X (e none) + ∑ j, u (some j) • pickedColumn X (e (some j)) := by
  ext i j
  rw [Matrix.add_apply, Matrix.sum_apply]
  change ∑ k, X (i,j) k * u (e.symm k) =
    u none * X (i,j) (e none) + ∑ l, u (some l) * X (i,j) (e (some l))
  have h := Equiv.sum_comp e (fun k => X (i,j) k * u (e.symm k))
  rw [← h, Fintype.sum_option]
  simp only [Equiv.symm_apply_apply, mul_comm]

theorem pickedColumn_kron (T : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (PairDim n) (PairDim n) ℂ) (j : PairDim n) :
    pickedColumn ((T ⊗ₖ 1) * X) j = T * pickedColumn X j := by
  ext i k
  change ((T ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X : Matrix (PairDim n) (PairDim n) ℂ) (i,k) j = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, pickedColumn, coefficients, Matrix.col_apply]

theorem reindexed_diagonal {p : PairDim n → ℝ} (e : Option (Fin m) ≃ PairDim n)
    (u : Option (Fin m) → ℂ) :
    ∑ j, p j * Complex.normSq (u (e.symm j)) =
      p (e none) * Complex.normSq (u none) + ∑ j, p (e (some j)) * Complex.normSq (u (some j)) := by
  have h := Equiv.sum_comp e (fun j => p j * Complex.normSq (u (e.symm j)))
  rw [← h, Fintype.sum_option]
  simp only [Equiv.symm_apply_apply]

theorem normalized_weight_is (a : ℂ) :
    complexCoordinates.re (PPT.Trace.sq a) = Complex.normSq a := by
  rw [square_complex]
  rfl

theorem assembledDensity_filter (T : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (PairDim n) (PairDim n) ℂ) (e : Option (Fin m) ≃ PairDim n)
    (a : Fin m → ℂ) (Y : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (h₀ : T * pickedColumn X (e none) = 1)
    (h₁ : ∀ j, T * pickedColumn X (e (some j)) = a j • Y j) :
    assembledDensity a Y = leftFilter T (X * Xᴴ) := by
  let L : Matrix (PairDim n) (PairDim n) ℂ := T ⊗ₖ 1
  have he : PPT.Singular.attach (PPT.Singular.eye n ℂ)
      (fun i => PPT.Inertia.smul (a i) (Y i)) = fun t => pickedColumn (L*X) (e t) := by
    funext t
    cases t with
    | none =>
      change PPT.Singular.eye n ℂ = pickedColumn (L*X) (e none)
      rw [eye_fin, show L = T ⊗ₖ 1 from rfl, pickedColumn_kron, h₀]
    | some j =>
      change a j • Y j = pickedColumn (L*X) (e (some j))
      rw [show L = T ⊗ₖ 1 from rfl, pickedColumn_kron, h₁]
  rw [assembledDensity, he, density_columns, leftFilter_congr]
  change (L*X) * (L*X)ᴴ = L * (X*Xᴴ) * Lᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end
end PPT.Concrete


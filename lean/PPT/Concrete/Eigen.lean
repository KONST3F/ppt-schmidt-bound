import PPT.Concrete.Matrices
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Complex eigenvalues, singular directions, and a phase normalization
-/

namespace PPT.Concrete

open scoped ComplexOrder ComplexConjugate BigOperators
open Matrix

noncomputable section

variable {n : Nat}

theorem matrixEigen_iff (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    PPT.Singular.HasEigenvalue M z ↔ Module.End.HasEigenvalue (Matrix.toLin' M) z := by
  constructor
  · intro ⟨v, hne, hv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩)
    · ext i
      simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, sigma_sum]
        using hv i
    · obtain ⟨i, hi⟩ := hne
      exact fun he => hi (congrFun he i)
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine ⟨v, ?_, fun i => ?_⟩
    · by_contra! h
      exact (Module.End.hasEigenvector_iff.mp hv).2 (funext h)
    · rw [sigma_sum]
      exact congrFun hv.apply_eq_smul i

theorem complex_eigenvalue_exists : PPT.Inertia.EigenvalueExists ℂ := by
  intro n M
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  exact ⟨z, (matrixEigen_iff M z).mpr hz⟩

theorem eigen_det_sub_zero (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (h : PPT.Singular.HasEigenvalue M z) : (M - z • 1).det = 0 := by
  obtain ⟨v, hv, hv'⟩ := h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hv
    exact fun h => hi (congrFun h i)
  · have hm : M *ᵥ v = z • v := by
      ext i
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, sigma_sum] using hv' i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hm, sub_self]

/-- Every pair spans a singular combination with nonzero coefficients; if the
pair is linearly independent the resulting matrix is nonzero as well. -/
theorem singular_combination (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ (a • A + b • B).det = 0 := by
  by_cases h : B.det = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simpa using h⟩
  · obtain ⟨z, hz⟩ := complex_eigenvalue_exists n (B⁻¹ * A)
    have he := eigen_det_sub_zero (B⁻¹ * A) z hz
    refine ⟨1, -z, Or.inl one_ne_zero, ?_⟩
    have hh : A - z • B = B * (B⁻¹ * A - z • 1) := by
      rw [Matrix.mul_sub, Matrix.mul_nonsing_inv_cancel_left B A (isUnit_iff_ne_zero.mpr h),
        Matrix.mul_smul, Matrix.mul_one]
    rw [one_smul, neg_smul, ← sub_eq_add_neg, hh, Matrix.det_mul, he, mul_zero]

/-- There is a unit phase whose square rotates a complex scalar to the
nonnegative ray. In particular no simple-spectrum perturbation occurs here. -/
theorem phase_exists (z : ℂ) : ∃ u : ℂ, PPT.Trace.sq u = 1 ∧ (u^2 * z).im = 0 ∧ 0 ≤ (u^2 * z).re := by
  by_cases h : z = 0
  · refine ⟨1, ?_, ?_, ?_⟩
    · simp [square_complex]
    · simp [h]
    · simp [h]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
    have hsn : s ≠ 0 := by
      intro ht
      exact h (by simpa [ht] using hs.symm)
    let k : ℝ := Real.sqrt (Complex.normSq s)
    have hk : 0 < k := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hsn)
    have hk' : k ^ 2 = Complex.normSq s := Real.sq_sqrt (Complex.normSq_nonneg _)
    have hkC : (k : ℂ) ^ 2 = (Complex.normSq s : ℂ) := by exact_mod_cast hk'
    have hne : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    let u : ℂ := star s / (k : ℂ)
    have hub : Complex.normSq u = 1 := by
      change Complex.normSq (star s / (k : ℂ)) = 1
      rw [Complex.normSq_div, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal,
        ← pow_two, hk', div_self (Complex.normSq_pos.mpr hsn).ne']
    have huv : u ^ 2 * z = (Complex.normSq s : ℂ) := by
      rw [← hs]
      change (star s / (k : ℂ)) ^ 2 * s ^ 2 = _
      calc
        (star s / (k : ℂ)) ^ 2 * s ^ 2 = (s * star s) ^ 2 / (k : ℂ) ^ 2 := by
          rw [div_pow, div_mul_eq_mul_div, mul_pow, mul_comm (star s ^ 2) (s ^ 2)]
        _ = (Complex.normSq s : ℂ) := by
          have hNorm : (Complex.normSq s : ℂ) ≠ 0 := hkC ▸ pow_ne_zero 2 hne
          rw [Complex.star_def, Complex.mul_conj, hkC, pow_two, mul_div_cancel_right₀ _ hNorm]
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [square_complex, hub, Complex.ofReal_one]
    · rw [huv, Complex.ofReal_im]
    · rw [huv, Complex.ofReal_re]
      exact Complex.normSq_nonneg s

end
end PPT.Concrete


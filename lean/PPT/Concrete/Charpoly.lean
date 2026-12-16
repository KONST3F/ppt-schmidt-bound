import PPT.Concrete.Eigen
import PPT.Concrete.Filters
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenvalues with algebraic multiplicity, and the same two trace moments

Rectangular deflation reduces the dimension by one. The characteristic
polynomial identity for a rectangular product ensures that the spectral
labels have algebraic, rather than only geometric, multiplicity.
-/

namespace PPT.Concrete

open scoped BigOperators Polynomial
open Matrix Polynomial

noncomputable section

variable {n : Nat}

theorem translated_eq_std (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    PPT.Inertia.translated A z = A + Matrix.scalar _ z := by
  ext i j
  change A i j + z * (if i = j then 1 else 0) = (A + Matrix.scalar (Fin n) z) i j
  rw [Matrix.add_apply, Matrix.scalar_apply]
  split <;> simp_all

theorem charpoly_drop {m : Nat} (L : Matrix (Fin (m+1)) (Fin m) ℂ)
    (R : Matrix (Fin m) (Fin (m+1)) ℂ) (z : ℂ) :
    Matrix.charpoly (PPT.Inertia.translated (PPT.Trace.mul (PPT.Frame.fin m) L R) z) =
      (X - C z) * Matrix.charpoly (PPT.Inertia.translated (PPT.Trace.mul (PPT.Frame.fin (m+1)) R L) z) := by
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ := L * R + Matrix.scalar _ z
  let B : Matrix (Fin m) (Fin m) ℂ := R * L + Matrix.scalar _ z
  have hA : PPT.Inertia.translated (PPT.Trace.mul (PPT.Frame.fin m) L R) z = A := by
    rw [mul_fin, translated_eq_std]
    rfl
  have hB : PPT.Inertia.translated (PPT.Trace.mul (PPT.Frame.fin (m+1)) R L) z = B := by
    rw [mul_fin, translated_eq_std]
    rfl
  rw [hA, hB]
  apply Polynomial.funext
  intro w
  have h := Matrix.charpoly_mul_comm_of_le L R (by simp)
  have he : Fintype.card (Fin (m+1)) - Fintype.card (Fin m) = 1 := by simp
  rw [he, pow_one] at h
  have hv := congrArg (Polynomial.eval (w - z)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Matrix.eval_charpoly] at hv
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.eval_charpoly]
  have hshift {k : Nat} (T : Matrix (Fin k) (Fin k) ℂ) :
      Matrix.scalar (Fin k) w - (T + Matrix.scalar (Fin k) z) =
        Matrix.scalar (Fin k) (w - z) - T := by
    rw [map_sub]
    abel
  have hleft := hshift (L * R)
  have hright := hshift (R * L)
  change (Matrix.scalar (Fin (m+1)) w - A).det = (w-z)*(Matrix.scalar (Fin m) w - B).det
  rw [show Matrix.scalar (Fin (m+1)) w - A = _ from hleft,
    show Matrix.scalar (Fin m) w - B = _ from hright]
  exact hv

/-- Labels all roots by the actual multiplicity, with both trace identities
for this same list. All eigenvectors may still be chosen independently. -/
theorem labelled_charpoly (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z : Fin n → ℂ,
      (∀ j, PPT.Singular.HasEigenvalue A (z j)) ∧
      A.charpoly = ∏ j, (X - C (z j)) ∧
      PPT.Trace.tr (PPT.Frame.fin n) A = PPT.sigma z ∧
      PPT.Inertia.traceSq A = PPT.sigma (fun i => z i * z i) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_, rfl, rfl⟩
    simp [Matrix.charpoly]
  | succ n ih =>
    obtain ⟨z₀,hz₀⟩ := complex_eigenvalue_exists n A
    obtain ⟨L,R,hA⟩ := PPT.Inertia.factor_shift hz₀
    subst A
    obtain ⟨z,hz,hχ,ht,hs⟩ := ih (PPT.Inertia.translated (PPT.Trace.mul (PPT.Frame.fin (n+1)) R L) z₀)
    obtain ⟨h₁,h₂⟩ := PPT.Inertia.drop_moments L R z₀
    refine ⟨Fin.cases z₀ z, ?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hz₀
      | succ j => exact PPT.Inertia.lift_eigenvalue L R hz₀ (hz j)
    · rw [charpoly_drop L R z₀, hχ, Fin.prod_univ_succ]
      rfl
    · rw [h₁, ht]
      rfl
    · unfold PPT.Inertia.traceSq at hs ⊢
      rw [h₂, hs]
      rfl

end
end PPT.Concrete


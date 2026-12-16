import PPT.Concrete.Frames
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis

/-!
# An actual Hermitian separating witness for a trace-one counterexample

The separation takes place in the ambient real vector space of complex
matrices. Symmetrizing the coordinate representative does not change
its evaluation on Hermitian matrices.
-/

namespace PPT.Concrete

open Set Matrix
open scoped BigOperators ComplexConjugate

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : Nat}

def traceReLinear : Matrix I I ℂ →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (Matrix.traceLinearMap I ℝ ℂ)

def tracePair (W X : Matrix I I ℂ) : ℝ := (W * X).trace.re

def dualCoordinates (f : Matrix I I ℂ →ₗ[ℝ] ℝ) : Matrix I I ℂ :=
  fun i j => ⟨f (Matrix.single j i 1), -f (Matrix.single j i Complex.I)⟩

omit [Fintype I] in
theorem single_split (i j : I) (z : ℂ) :
    Matrix.single i j z =
      z.re • Matrix.single i j (1 : ℂ) + z.im • Matrix.single i j Complex.I := by
  rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
  congr 1
  rw [Complex.real_smul, Complex.real_smul, mul_one]
  exact (Complex.re_add_im z).symm

theorem dualCoordinates_pair (f : Matrix I I ℂ →ₗ[ℝ] ℝ) (X : Matrix I I ℂ) :
    tracePair (dualCoordinates f) X = f X := by
  have he : f X = ∑ i, ∑ j, f (Matrix.single i j (X i j)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
  rw [he]
  unfold tracePair Matrix.trace
  change Complex.reAddGroupHom (∑ i, ∑ j, dualCoordinates f i j * X j i) = _
  simp only [map_sum, Complex.coe_reAddGroupHom]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [single_split i j (X i j), map_add, map_smul, map_smul, Complex.mul_re]
  change f (Matrix.single i j 1) * (X i j).re - (-f (Matrix.single i j Complex.I)) * (X i j).im =
    (X i j).re * f (Matrix.single i j 1) + (X i j).im * f (Matrix.single i j Complex.I)
  ring

end
end PPT.Concrete


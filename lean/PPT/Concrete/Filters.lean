import PPT.Concrete.Matrices
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Local coordinate maps in ordinary complex matrix notation
-/

namespace PPT.Concrete

open scoped ComplexOrder ComplexConjugate BigOperators Kronecker
open Matrix
noncomputable section

variable {A B C I : Type}

theorem total_fintype [Fintype I] (f : I → ℂ) :
    PPT.total (frameOfFintype I).items f = ∑ i, f i := by
  simpa only [PPT.ip, PPT.total, bar_complex, star_one, mul_one] using
    ip_fintype f (fun _ => 1)

theorem total_fin {n : Nat} (f : Fin n → ℂ) :
    PPT.total (List.finRange n) f = ∑ i, f i := by
  simpa only [PPT.ip, PPT.total, bar_complex, star_one, mul_one] using ip_fin f (fun _ => 1)

theorem mul_fin {n : Nat} (A : Matrix I (Fin n) ℂ) (B : Matrix (Fin n) C ℂ) :
    PPT.Trace.mul (PPT.Frame.fin n) A B = A * B := by
  ext i j
  exact total_fin _

theorem tr_fin {n : Nat} (A : Matrix (Fin n) (Fin n) ℂ) :
    PPT.Trace.tr (PPT.Frame.fin n) A = Matrix.trace A :=
  total_fin _

theorem eye_fin (n : Nat) :
    PPT.Singular.eye n ℂ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  exact (Matrix.one_apply (i := i) (j := j)).symm

theorem smul_matrix (a : ℂ) (M : Matrix A B ℂ) :
    (fun i j => a * M i j) = a • M := rfl

/-- Left local congruence, using one coordinate per element of A. -/
def leftFilter [Fintype A] (T : Matrix C A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (C × B) (C × B) ℂ :=
  PPT.act (frameOfFintype A) T ρ

theorem leftFilter_apply [Fintype A] (T : Matrix C A ℂ) (ρ : Matrix (A × B) (A × B) ℂ)
    (i j : C × B) :
    leftFilter T ρ i j = ∑ a, T i.1 a * ∑ b, star (T j.1 b) * ρ (a,i.2) (b,j.2) := by
  simp only [leftFilter, PPT.act, total_fintype, bar_complex]

theorem leftFilter_congr [Fintype A] [Fintype B] [DecidableEq B]
    (T : Matrix C A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    leftFilter T ρ = (T ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (T ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [leftFilter_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_one, mul_zero, apply_ite, star_zero]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem leftFilter_gamma [Fintype A] (T : Matrix C A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTranspose (leftFilter T ρ) = leftFilter (T.map star) (partialTranspose ρ) :=
  PPT.act_gamma (frameOfFintype A) T ρ

theorem leftFilter_positive [Fintype A] [Fintype B] [Fintype C]
    (T : Matrix C A ℂ) {ρ : Matrix (A × B) (A × B) ℂ} (h : ρ.PosSemidef) :
    (leftFilter T ρ).PosSemidef :=
  (positive_iff_posSemidef _).mp (PPT.act_positive _ _ ((positive_iff_posSemidef _).mpr h))

theorem leftFilter_ppt [Fintype A] [Fintype B] [Fintype C]
    (T : Matrix C A ℂ) {ρ : Matrix (A × B) (A × B) ℂ}
    (h : ρ.PosSemidef ∧ (partialTranspose ρ).PosSemidef) :
    (leftFilter T ρ).PosSemidef ∧ (partialTranspose (leftFilter T ρ)).PosSemidef :=
  (ppt_iff_posSemidef _).mp (PPT.act_ppt _ _ ((ppt_iff_posSemidef _).mpr h))

theorem leftFilter_schmidt [Fintype A] (T : Matrix C A ℂ) {ρ : Matrix (A × B) (A × B) ℂ}
    {r : Nat} (h : SchmidtNumberLE r ρ) : SchmidtNumberLE r (leftFilter T ρ) :=
  PPT.act_schmidt _ _ h

theorem leftFilter_one [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : leftFilter (1 : Matrix A A ℂ) ρ = ρ := by
  rw [leftFilter_congr, Matrix.one_kronecker_one, Matrix.conjTranspose_one, one_mul, mul_one]

theorem leftFilter_comp [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] {D : Type}
    (T : Matrix C A ℂ) (S : Matrix D C ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    leftFilter S (leftFilter T ρ) = leftFilter (S * T) ρ := by
  rw [leftFilter_congr, leftFilter_congr, leftFilter_congr,
    ← show (1 : Matrix B B ℂ) * 1 = 1 from one_mul 1, Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_mul]
  simp only [one_mul, Matrix.mul_assoc]

theorem leftFilter_schmidt_iff [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T : Matrix A A ℂ) (hT : IsUnit T.det) (ρ : Matrix (A × B) (A × B) ℂ) (r : Nat) :
    SchmidtNumberLE r (leftFilter T ρ) ↔ SchmidtNumberLE r ρ := by
  refine ⟨fun h => ?_, leftFilter_schmidt T⟩
  have hh := leftFilter_schmidt T⁻¹ h
  rwa [leftFilter_comp, Matrix.nonsing_inv_mul T hT, leftFilter_one] at hh

theorem leftFilter_posDef [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {T : Matrix A A ℂ} (hT : IsUnit T.det) {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.PosDef) : (leftFilter T ρ).PosDef := by
  rw [leftFilter_congr]
  apply hρ.mul_mul_conjTranspose_same
  intro x y he
  let V := T⁻¹ ⊗ₖ (1 : Matrix B B ℂ)
  have he' : (T ⊗ₖ (1 : Matrix B B ℂ)) * V = 1 := by
    unfold V
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv T hT, one_mul,
      Matrix.one_kronecker_one]
  simpa only [Matrix.vecMul_vecMul, he', Matrix.vecMul_one] using congrArg (fun w => w ᵥ* V) he

end
end PPT.Concrete


import PPT.Four.Angles
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-! The derivative determinant of the ordered cumulative masses on one factor. -/
namespace PPT.Four.AngularJacobian

open PPT.Four.Angles
open scoped BigOperators
noncomputable section

def radiusMass {n : Nat} (t : Fin n → ℝ) (k : Nat) : ℝ := (radPrefix t k)^2

def derivative {n : Nat} (t : Fin n → ℝ) (k : Nat) : (Fin n → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fun x => radiusMass x k) t

theorem radiusMass_smooth {n : Nat} (k : Nat) :
    ContDiff ℝ ⊤ (fun t : Fin n → ℝ => radiusMass t k) :=
  (radPrefix_smooth k).pow 2

theorem radiusMass_zero {n : Nat} (t : Fin n → ℝ) : radiusMass t 0 = 1 := by
  simp [radiusMass,prefix_zero]

theorem radiusMass_succ {n : Nat} (t : Fin n → ℝ) (i : Fin n) :
    radiusMass t (i.val+1) = radiusMass t i.val * Real.sin (t i)^2 := by
  simp only [radiusMass,prefix_succ_at,mul_pow]

theorem derivative_zero {n : Nat} (t : Fin n → ℝ) : derivative t 0 = 0 := by
  unfold derivative
  simp only [radiusMass_zero]; exact fderiv_const_apply 1

theorem derivative_step {n : Nat} (t v : Fin n → ℝ) (i : Fin n) :
    derivative t (i.val+1) v =
    Real.sin (t i)^2 * derivative t i.val v +
      (radiusMass t i.val * Real.sin (2*t i)) * v i := by
  have H := HasDerivAt.comp_hasFDerivAt t (Real.hasDerivAt_sin (t i)) (hasFDerivAt_apply (𝕜 := ℝ) i t)
  have H' := ((radiusMass_smooth i.val).differentiable (by simp) t).hasFDerivAt
  have He := (H'.mul (H.pow 2)).fderiv
  change fderiv ℝ (fun q => radiusMass q i.val * Real.sin (q i)^2) t = _ at He
  unfold derivative
  simp_rw [radiusMass_succ]
  rw [He]
  simp [Real.sin_two_mul]
  ring

theorem derivative_off {n : Nat} (t : Fin n → ℝ) (j : Fin n) (k : Nat) (h : k ≤ j.val) :
    derivative t k (Pi.single j 1) = 0 := by
  induction k with
  | zero => simp [derivative_zero]
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have hij : i ≠ j := by intro e; have he := congrArg Fin.val e; change k=j.val at he; omega
    change derivative t (i.val+1) (Pi.single j 1) = 0
    rw [derivative_step,ih (by omega),Pi.single_eq_of_ne hij]
    ring

theorem derivative_diag {n : Nat} (t : Fin n → ℝ) (i : Fin n) :
    derivative t (i.val+1) (Pi.single i 1) =
      radiusMass t i.val * Real.sin (2*t i) := by
  rw [derivative_step,derivative_off t i i.val le_rfl,Pi.single_eq_same,mul_zero,zero_add,mul_one]

def radialMatrix {n : Nat} (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => derivative t (i.val+1) (Pi.single j 1))

theorem radialMatrix_triangular {n : Nat} (t : Fin n → ℝ) :
    (radialMatrix t).IsLowerTriangular := by
  intro i j h
  exact derivative_off t j (i.val+1) (by exact h)

theorem radialMatrix_det {n : Nat} (t : Fin n → ℝ) :
    (radialMatrix t).det = ∏ i : Fin n, radiusMass t i.val * Real.sin (2*t i) := by
  rw [Matrix.det_of_isLowerTriangular _ (radialMatrix_triangular t)]
  exact Finset.prod_congr rfl (fun i _ => derivative_diag t i)

theorem radialMatrix_density {n : Nat} (t : Fin n → ℝ) :
    (n.factorial : ℝ) * (radialMatrix t).det = angularDensity t := by
  rw [radialMatrix_det]
  rfl

/-- Telescoping against an arbitrary phase label. This is the scalar coefficient
identity behind θ = dφ₀ + Σᵢ rᵢ₊₁(dφᵢ₊₁−dφᵢ). -/
theorem mass_rewrite {n : Nat} (t : Fin n → ℝ) (y : Fin (n+1) → ℝ) :
    (∑ j, (amp t j)^2 * y j) =
      y 0 + ∑ i : Fin n, radiusMass t (i.val+1) * (y i.succ-y i.castSucc) := by
  rw [Fin.sum_univ_castSucc, amp_last]
  simp_rw [amp_sq_diff]
  change ((∑ i : Fin n, (radiusMass t i.val-radiusMass t (i.val+1)) * y i.castSucc)
    + radiusMass t n * y (Fin.last n)) = _
  have h : (∑ i : Fin n, radiusMass t i.val * y i.castSucc) +
      radiusMass t n * y (Fin.last n) =
      y 0 + ∑ i : Fin n, radiusMass t (i.val+1) * y i.succ := by
    calc
      _ = ∑ i : Fin (n+1), radiusMass t i.val * y i := (Fin.sum_univ_castSucc _).symm
      _ = _ := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero,radiusMass_zero,one_mul,Fin.val_succ]
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
  linarith

theorem derivative_amp_square_castSucc {n : Nat} (t : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (fun x => (amp x i.castSucc)^2) t =
      derivative t i.val - derivative t (i.val+1) := by
  simp_rw [amp_sq_diff]
  exact ((radiusMass_smooth i.val).differentiable (by simp) t
    |>.hasFDerivAt.sub ((radiusMass_smooth (i.val+1)).differentiable (by simp) t).hasFDerivAt).fderiv

theorem derivative_amp_square_last {n : Nat} (t : Fin n → ℝ) :
    fderiv ℝ (fun x => (amp x (Fin.last n))^2) t = derivative t n := by
  simp_rw [amp_last]
  rfl

end
end PPT.Four.AngularJacobian

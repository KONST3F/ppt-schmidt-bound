import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The first three coefficients of a determinant and exponential damper

The second coefficient follows from
det(I+XM)det(I-XM)=det(I-X²M²). This avoids a derivative of the
adjugate or a diagonalizability hypothesis on M.
-/

namespace PPT.Concrete

open scoped Polynomial BigOperators
open Matrix Polynomial

noncomputable section
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def detUnit (M : Matrix ι ι ℂ) : ℂ[X] :=
  ((1 : Matrix ι ι ℂ[X]) + (X:ℂ[X]) • M.map (C : ℂ →+* ℂ[X])).det

theorem detUnit_comp (M : Matrix ι ι ℂ) (z : ℂ[X]) :
    (detUnit M).comp z = (1+z • M.map C).det := by
  change (eval₂RingHom C z) (detUnit M) = _
  unfold detUnit
  rw [RingHom.map_det]
  congr 1
  funext i j
  change (((1 : Matrix ι ι ℂ[X]) + (X:ℂ[X]) • M.map C) i j).eval₂ C z = _
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X]
  by_cases h : i=j <;> simp only [h,↓reduceIte,Polynomial.eval₂_one,Polynomial.eval₂_zero]

theorem detUnit_eval (M : Matrix ι ι ℂ) (z : ℂ) :
    (detUnit M).eval z = (1+z • M).det := by
  change (evalRingHom z) (detUnit M) = _
  unfold detUnit
  rw [RingHom.map_det]
  congr 1
  funext i j
  change (((1 : Matrix ι ι ℂ[X]) + (X:ℂ[X]) • M.map C) i j).eval z = _
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  by_cases h : i=j <;> simp only [h,↓reduceIte,Polynomial.eval_one,Polynomial.eval_zero]

@[simp] theorem detUnit_coeff_zero (M : Matrix ι ι ℂ) : (detUnit M).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero,detUnit_eval]
  simp

@[simp] theorem detUnit_coeff_one (M : Matrix ι ι ℂ) : (detUnit M).coeff 1 = M.trace :=
  by simpa only [detUnit] using Matrix.coeff_det_one_add_X_smul_one M

private theorem mul_coeff_two (p q : ℂ[X]) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2+p.coeff 1*q.coeff 1+p.coeff 2*q.coeff 0 := by
  have h : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  rw [Polynomial.coeff_mul,h]
  norm_num [Finset.sum_insert,add_assoc]

private theorem one_add_mul_one_sub {S : Type*} [Ring S] (x : S) :
    (1+x)*(1-x)=1-x*x := by
  simp only [_root_.mul_sub,add_mul,mul_one,one_mul]
  abel

theorem detUnit_even_product (M : Matrix ι ι ℂ) :
    detUnit M * (detUnit M).comp (-X) = expand ℂ 2 (detUnit (-(M*M))) := by
  rw [detUnit_comp,Polynomial.expand_eq_comp_X_pow,detUnit_comp]
  unfold detUnit
  rw [← Matrix.det_mul]
  congr 1
  let A : Matrix ι ι ℂ[X] := M.map C
  have hh : (-(M*M)).map C = -(A*A) := by
    rw [Matrix.map_neg _ (C : ℂ →+* ℂ[X]).map_neg,Matrix.map_mul]
  rw [hh]
  change (1+X • A)*(1+(-X) • A) = 1+X^2 • (-(A*A))
  rw [neg_smul,← sub_eq_add_neg,smul_neg,← sub_eq_add_neg]
  calc
    _ = 1-(X • A)*(X • A) := one_add_mul_one_sub _
    _ = _ := by
      have hh' : (X:ℂ[X]) • A * ((X:ℂ[X]) • A) =
          (X:ℂ[X])^2 • (A*A) := by
        calc
          _ = X • (A*(X • A)) := Matrix.smul_mul _ _ _
          _ = X • (X • (A*A)) := congrArg (fun B : Matrix ι ι ℂ[X] => X • B) (Matrix.mul_smul _ _ _)
          _ = _ := by simp only [smul_smul,pow_two]
      rw [hh']

/-- The Hessian trace does not require simple spectrum of the matrix
in the varying direction. -/
theorem detUnit_coeff_two (M : Matrix ι ι ℂ) :
    2*(detUnit M).coeff 2 = M.trace^2-(M*M).trace := by
  have h := congrArg (fun p : ℂ[X] => p.coeff 2) (detUnit_even_product M)
  have e : (-X:ℂ[X])=C (-1)*X := by simp
  have hex : (expand ℂ 2 (detUnit (-(M*M)))).coeff 2 = (detUnit (-(M*M))).coeff 1 := by
    simpa only [one_mul] using Polynomial.coeff_expand_mul (by decide : 0 < 2) (detUnit (-(M*M))) 1
  rw [e,mul_coeff_two,hex] at h
  simp only [Polynomial.comp_C_mul_X_coeff,detUnit_coeff_zero,detUnit_coeff_one,Matrix.trace_neg] at h
  norm_num at h
  linear_combination h

def dampPolynomial (b : ℂ) (N : Nat) : ℂ[X] :=
  ∑ j ∈ Finset.range N, monomial j ((-b)^j/(j.factorial:ℂ))

theorem dampPolynomial_coeff (b : ℂ) {N j : Nat} (hj : j < N) :
    (dampPolynomial b N).coeff j = (-b)^j/(j.factorial:ℂ) := by
  simp only [dampPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  · intro i hi hne
    simp [hne]

def dampedLine (M : Matrix ι ι ℂ) (b : ℂ) (N : Nat) :=
  detUnit M * dampPolynomial b N

/-- The first three coefficients are exact at every truncation N≥3.
They coincide with the corresponding coefficients of the full
exponential normalization once convergence is established. -/
theorem dampedLine_jet (M : Matrix ι ι ℂ) (b : ℂ) {N : Nat} (hN : 3 ≤ N) :
    (dampedLine M b N).coeff 0 = 1 ∧
    (dampedLine M b N).coeff 1 = M.trace-b ∧
    2*(dampedLine M b N).coeff 2 = (M.trace-b)^2-(M*M).trace := by
  have h₀ : (dampPolynomial b N).coeff 0 = 1 := by
    rw [dampPolynomial_coeff b (by omega : 0 < N)]
    norm_num
  have h₁ : (dampPolynomial b N).coeff 1 = -b := by
    rw [dampPolynomial_coeff b (by omega : 1 < N)]
    norm_num
  have h₂ : (dampPolynomial b N).coeff 2 = b^2/2 := by
    rw [dampPolynomial_coeff b (by omega : 2 < N)]
    norm_num
  unfold dampedLine
  rw [Polynomial.mul_coeff_zero,Polynomial.mul_coeff_one,mul_coeff_two,
      h₀,h₁,h₂,detUnit_coeff_zero,detUnit_coeff_one]
  refine ⟨by ring,by ring,?_⟩
  linear_combination detUnit_coeff_two M

theorem dampedLine_eval (M : Matrix ι ι ℂ) (b : ℂ) (N : Nat) (z : ℂ) :
    (dampedLine M b N).eval z =
      (1+z • M).det * (∑ j ∈ Finset.range N, (-b*z)^j/(j.factorial:ℂ)) := by
  unfold dampedLine dampPolynomial
  rw [Polynomial.eval_mul,detUnit_eval,Polynomial.eval_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.eval_monomial,mul_pow]
  ring

end
end PPT.Concrete


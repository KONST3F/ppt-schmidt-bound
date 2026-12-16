import PPT.Concrete.MatrixJets
import PPT.Concrete.AnalyticScalars
import Mathlib.Analysis.Complex.Exponential

/-! Pointwise determinant estimates at the two tangent scales. -/

namespace PPT.Concrete

open scoped BigOperators
open Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem power_tangent (n : ℕ) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    x^n ≤ u^n*Real.exp ((n:ℝ)*(x/u-1)) := by
  have hh := Real.add_one_le_exp (x/u-1)
  have he : x ≤ u*Real.exp (x/u-1) := by
    have := mul_le_mul_of_nonneg_left hh hu.le
    have et : u*(x/u-1+1)=x := by field_simp; ring
    rwa [et] at this
  have := pow_le_pow_left₀ hx he n
  rwa [mul_pow,←Real.exp_nat_mul] at this

/-- Reciprocal squared determinant with its linear real tilt. -/
def inverseTilt (d : ℕ) (D : Matrix ι ι ℂ) (z : ℝ) :=
  Real.exp (-(d:ℝ)*z) / Complex.normSq D.det

def analyticLine (A : Matrix ι ι ℂ) (b z : ℂ) : ℂ :=
  (1+z • A).det * Complex.exp (-b*z)

theorem det_resolvent (M R B : Matrix ι ι ℂ) (z : ℂ) (hR : M*R=1)
    (hM : M.det ≠ 0) :
    (1+z • (R*B)).det = (M+z • B).det/M.det := by
  have hh : M*(1+z • (R*B)) = M+z • B := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←mul_assoc,hR,Matrix.one_mul]
  have h := congrArg Matrix.det hh
  rw [Matrix.det_mul] at h
  apply (eq_div_iff hM).mpr
  rwa [mul_comm]

theorem norm_analytic_line (M R B : Matrix ι ι ℂ) (b z : ℂ) (hR : M*R=1)
    (hM : M.det ≠ 0) :
    Complex.normSq (analyticLine (R*B) b z) =
      Complex.normSq (M+z • B).det*Real.exp (-2*(b*z).re)/Complex.normSq M.det := by
  have he : Complex.normSq (Complex.exp (-b*z))=Real.exp (-2*(b*z).re) := by
    rw [← Complex.sq_norm,Complex.norm_exp,← Real.exp_nat_mul,neg_mul,Complex.neg_re]
    norm_num
    ring
  unfold analyticLine
  rw [Complex.normSq_mul,det_resolvent _ _ _ _ hR hM,Complex.normSq_div,he]
  ring

/-- At the radius 1/√(d Q(B)), the normalized determinant has squared
pointwise bound e F⁻². This is obtained via the tangent to the power,
not differentiation of a determinant. -/
theorem tail_analytic_line (n : ℕ) (M R B : Matrix ι ι ℂ)
    (z₀ q : ℝ) (u ζ : ℂ) (hR : M*R=1) (hM : M.det ≠ 0)
    (hr : (n:ℝ)*q*Complex.normSq ζ=1)
    (hQ : 0 ≤ 1-z₀+2*(u*ζ).re+q*Complex.normSq ζ)
    (hdet : Complex.normSq (M+ζ • B).det ≤
      (1-z₀+2*(u*ζ).re+q*Complex.normSq ζ)^n) :
    Complex.normSq (analyticLine (R*B) ((n:ℂ)*u) ζ) ≤
      Real.exp 1*inverseTilt n M z₀ := by
  rw [norm_analytic_line _ _ _ _ _ hR hM]
  have hd := Complex.normSq_nonneg M.det
  have e₁ : (((n:ℂ)*u)*ζ).re=(n:ℝ)*(u*ζ).re := by
    rw [mul_assoc,Complex.mul_re]
    simp
  rw [e₁]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdet (Real.exp_pos _).le) hd)
  have hb := power_tangent n hQ (by norm_num : (0:ℝ)<1)
  simp only [one_pow,one_mul,div_one] at hb
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) hd)
  rw [← Real.exp_add]
  have hex : (n:ℝ)*(1-z₀+2*(u*ζ).re+q*Complex.normSq ζ-1) - 2*((n:ℝ)*(u*ζ).re) =
      1+(-(n:ℝ)*z₀) := by
    linear_combination hr
  rw [show (n:ℝ)*(1-z₀+2*(u*ζ).re+q*Complex.normSq ζ-1)+(-2)*((n:ℝ)*(u*ζ).re) =
      (n:ℝ)*(1-z₀+2*(u*ζ).re+q*Complex.normSq ζ-1)-2*((n:ℝ)*(u*ζ).re) by ring,
      hex,Real.exp_add]
  unfold inverseTilt
  rw [mul_div_assoc]

/-- At the mixed radius, normalize the tangent at d/(d−2) instead.
For q_B=2 this cancels the entire linear coefficient with (d−2)u. -/
theorem mixed_analytic_line {n : ℕ} (hn : 2 < n) (M R B : Matrix ι ι ℂ)
    (z₀ : ℝ) (u ζ : ℂ) (hR : M*R=1) (hM : M.det ≠ 0)
    (hr : Complex.normSq ζ=1/((n:ℝ)-2))
    (hQ : 0 ≤ 1-z₀+2*(u*ζ).re+2*Complex.normSq ζ)
    (hdet : Complex.normSq (M+ζ • B).det ≤
      (1-z₀+2*(u*ζ).re+2*Complex.normSq ζ)^n) :
    Complex.normSq (analyticLine (R*B) (((n:ℂ)-2)*u) ζ) ≤
      ((n:ℝ)/((n:ℝ)-2))^n*Real.exp (2*z₀)*inverseTilt n M z₀ := by
  rw [norm_analytic_line _ _ _ _ _ hR hM]
  have hd := Complex.normSq_nonneg M.det
  have hnR : (2:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ)-2 := by linarith
  have hnn : 0 < (n:ℝ) := by linarith
  let u₀ := (n:ℝ)/((n:ℝ)-2)
  have hu₀ : 0 < u₀ := div_pos hnn hn'
  have e₁ : ((((n:ℂ)-2)*u)*ζ).re=((n:ℝ)-2)*(u*ζ).re := by
    rw [mul_assoc,Complex.mul_re]
    simp
  rw [e₁]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdet (Real.exp_pos _).le) hd)
  have hb := power_tangent n hQ hu₀
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) hd)
  rw [mul_assoc,← Real.exp_add,hr]
  have hex : (n:ℝ)*((1-z₀+2*(u*ζ).re+2*(1/((n:ℝ)-2)))/u₀-1) +
      (-2)*(((n:ℝ)-2)*(u*ζ).re) = 2*z₀+(-(n:ℝ)*z₀) := by
    dsimp only [u₀]
    field_simp [hnn.ne',hn'.ne']
    ring
  rw [hex,Real.exp_add]
  unfold inverseTilt
  rw [← mul_assoc,mul_div_assoc]

end
end PPT.Concrete


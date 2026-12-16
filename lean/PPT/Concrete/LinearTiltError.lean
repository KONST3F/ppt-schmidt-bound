import PPT.Concrete.Scalars
import PPT.Analytic.Error
import Mathlib.Analysis.Complex.Basic

/-!
# Pointwise linear error in the tilted mixed determinant

The two spectral algebra identities are separated from the one real
numerical inequality. The common correction is subtracted here and
will vanish only after summing via Im tr(D²)=0.
-/

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex

noncomputable section

def scalarDen (a s : ℝ) (z : ℂ) := (a:ℂ)+(s:ℂ)*I*z
def scalarNum (a s : ℝ) (z : ℂ) := (s:ℂ)*I+(a:ℂ)*z
def scalarTurn (a s : ℝ) (z : ℂ) := scalarNum a s z / scalarDen a s z

theorem scalarDen_ne {a s : ℝ} {z : ℂ} (h : a^2+s^2=1) (hx : z.re ≠ 0) :
    scalarDen a s z ≠ 0 := by
  intro hv
  have he := congrArg Complex.im hv
  simp [scalarDen,Complex.mul_re,Complex.mul_im] at he
  have hs : s=0 := Or.resolve_right he hx
  have he' := congrArg Complex.re hv
  simp [scalarDen,hs] at he'
  simp [he',hs] at h

theorem numerator_center (a s : ℝ) (z : ℂ) :
    scalarNum a s z-(z.re:ℂ)*scalarDen a s z =
      ((a:ℂ)*I+(s*z.re:ℝ))*(z.im:ℂ) + (s*(1-z.re^2):ℝ)*I := by
  apply Complex.ext <;>
    simp [scalarNum,scalarDen,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,pow_two] <;> ring

theorem normSq_linear_identity (a s : ℝ) (z : ℂ) (h : a^2+s^2=1) :
    scalarNum a s z - ((a^2:ℝ)*z+(s^2:ℝ)*star z)*scalarDen a s z -
        (2*a*s*z.im:ℝ)*scalarNum a s z =
      (s*(1-Complex.normSq z):ℝ)*I := by
  apply Complex.ext
  · simp [scalarNum,scalarDen,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
       Complex.ofReal_re,Complex.ofReal_im,pow_two]
    linear_combination (-a*z.re)*(h)
  · simp [scalarNum,scalarDen,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
       Complex.ofReal_re,Complex.ofReal_im,pow_two]
    linear_combination (-(a*z.im+s*z.re^2+s*z.im^2))*(h)

def localLinearErr (a s : ℝ) (z : ℂ) :=
  scalarTurn a s z - ((a^2:ℝ)*z+(s^2:ℝ)*star z) - (2*a*s*z.im*z.re:ℝ)

theorem localLinear_factor {a s : ℝ} {z : ℂ} (h : a^2+s^2=1) (hx : z.re ≠ 0) :
    localLinearErr a s z =
      ((s*(1-Complex.normSq z):ℝ)*I
        +(2*a*s*z.im:ℝ)*(((a:ℂ)*I+(s*z.re:ℝ))*(z.im:ℂ)+(s*(1-z.re^2):ℝ)*I)) /
        scalarDen a s z := by
  have hd := scalarDen_ne h hx
  apply (eq_div_iff hd).mpr
  unfold localLinearErr scalarTurn
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hd,← numerator_center]
  have h₁ := normSq_linear_identity a s z h
  push_cast
  push_cast at h₁
  linear_combination h₁

/-- The numerically sharp 1.1 factor, now for the actual complex
resolvent response at a given angle and eigenvalue. -/
theorem localLinear_bound {a s : ℝ} {z : ℂ}
    (h : a^2+s^2=1) (hx : z.re ≠ 0) (hnorm : Complex.normSq z ≤ 1)
    (hδ : 1-(z*z).re ≤ 1) :
    ‖localLinearErr a s z‖ ≤ (11/10:ℝ)*(1-(z*z).re) / ‖scalarDen a s z‖ := by
  let A := |a|
  let S := |s|
  let y := |z.im|
  let u := 1-Complex.normSq z
  have hA : 0 ≤ A := abs_nonneg _
  have hS : 0 ≤ S := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hu : 0 ≤ u := sub_nonneg.mpr hnorm
  have hAS : A^2+S^2=1 := by unfold A S; rw [sq_abs,sq_abs,h]
  have hz : 1-(z*z).re = u+2*y^2 := by
    unfold u y
    rw [sq_abs,Complex.mul_re,Complex.normSq_apply]
    ring
  have hydef : u+2*y^2 ≤ 1 := hz ▸ hδ
  have hreal : 1-z.re^2 = u+y^2 := by
    unfold u y
    rw [sq_abs,Complex.normSq_apply]
    ring
  have hcop : ‖(a:ℂ)*I+(s*z.re:ℝ)‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im]
    have hz : z.re*z.re+z.im*z.im ≤ 1 := hnorm
    have hh := mul_le_mul_of_nonneg_left (show z.re^2 ≤ 1 by nlinarith [sq_nonneg z.im]) (sq_nonneg s)
    nlinarith
  have hn1 : ‖(s*(1-Complex.normSq z):ℝ)*I‖=S*u := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact congrArg (fun z₀ : ℝ => S*z₀) (abs_of_nonneg hu)
  have hn2 : ‖((2*a*s*z.im:ℝ) : ℂ)‖=2*A*S*y := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    rfl
  have hn3 : ‖(s*(1-z.re^2):ℝ)*I‖=S*(u+y^2) := by
    rw [hreal]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ u+y^2)]
  have hv : ‖((a:ℂ)*I+(s*z.re:ℝ))*(z.im:ℂ)+(s*(1-z.re^2):ℝ)*I‖ ≤ y+S*(u+y^2) := by
    apply le_trans (norm_add_le _ _)
    rw [hn3,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_right hcop hy
    change ‖(a:ℂ)*I+(s*z.re:ℝ)‖ * y ≤ 1*y at hh
    change ‖(a:ℂ)*I+(s*z.re:ℝ)‖ * y+S*(u+y^2) ≤ y+S*(u+y^2)
    linarith
  have hs : ‖(s*(1-Complex.normSq z):ℝ)*I
        +(2*a*s*z.im:ℝ)*(((a:ℂ)*I+(s*z.re:ℝ))*(z.im:ℂ)+(s*(1-z.re^2):ℝ)*I)‖ ≤
      S*u+2*A*S*y*(y+S*(u+y^2)) := by
    apply le_trans (norm_add_le _ _)
    rw [hn1,norm_mul,hn2]
    gcongr
  rw [localLinear_factor h hx,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply le_trans hs
  have hpoly := PPT.Analytic.linear_error hA hS hAS hy hu hydef
  rw [hz]
  nlinarith

end
end PPT.Concrete


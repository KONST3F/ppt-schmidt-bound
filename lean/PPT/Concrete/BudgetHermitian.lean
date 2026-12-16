
import PPT.Concrete.DeterminantMajorant
import PPT.Concrete.DeterminantBessel

/-! The Hermitian form on supplied coefficients, not on matrix representatives. -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix
noncomputable section

variable {n m : ℕ}

theorem concreteComb_sum (Y : Fin m → CMat n) (w : Fin m → ℂ) :
    concreteComb Y w = ∑ i, w i • Y i := by
  ext i j
  unfold concreteComb PPT.Singular.combination
  change PPT.total (List.finRange m) _ = _
  rw [total_fin_C,Matrix.sum_apply]
  rfl

theorem concreteComb_affine (Y : Fin m → CMat n) (w v : Fin m → ℂ) (z : ℂ) :
    concreteComb Y (fun i => w i+z*v i) = concreteComb Y w+z • concreteComb Y v := by
  simp only [concreteComb_sum,add_smul,smul_smul,Finset.sum_add_distrib,Finset.smul_sum]

def axis (i j : Fin m) : ℂ := if j=i then 1 else 0

theorem comboAxis (Y : Fin m → CMat n) (i : Fin m) (b : ℂ) :
    concreteComb Y (fun j => b*axis i j) = b • Y i := by
  classical
  rw [concreteComb_sum,Finset.sum_eq_single i]
  · simp [axis]
  · intro j hj hne
    simp [axis,hne]
  · simp

theorem axis_norm (i : Fin m) (b : ℂ) :
    (∑ j, Complex.normSq (b*axis i j))=Complex.normSq b := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j hj hne
    simp [axis,hne]
  · simp

def coeffMatrix (Y : Fin m → CMat n) (a : ℂ) (w : Fin m → ℂ) : CMat n :=
  a • (1:CMat n) + concreteComb Y w

def budgetCross (Y : Fin m → CMat n) (a : ℂ) (w : Fin m → ℂ) (b : ℂ) (v : Fin m → ℂ) :=
  conj a*b + (∑ i, conj (w i)*v i) +
    (conj a*(concreteComb Y v).trace + conj (concreteComb Y w).trace*b)/(n:ℂ)

theorem coeffMatrix_affine (Y : Fin m → CMat n) (a b z : ℂ) (w v : Fin m → ℂ) :
    coeffMatrix Y (a+z*b) (fun i => w i+z*v i) = coeffMatrix Y a w+z • coeffMatrix Y b v := by
  simp only [coeffMatrix,concreteComb_affine,add_smul,smul_add,smul_smul]
  abel

private theorem sq_affine (a b z : ℂ) :
    Complex.normSq (a+z*b) =
      Complex.normSq a+Complex.normSq z*Complex.normSq b+2*(z*(conj a*b)).re := by
  rw [Complex.normSq_add,Complex.normSq_mul]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

private theorem trace_affine (Y : Fin m → CMat n) (w v : Fin m → ℂ) (z : ℂ) :
    (concreteComb Y (fun i => w i+z*v i)).trace =
      (concreteComb Y w).trace+z*(concreteComb Y v).trace := by
  rw [concreteComb_affine,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]

theorem budget_affine (Y : Fin m → CMat n) (a b z : ℂ) (w v : Fin m → ℂ) :
    determinant_budget Y (a+z*b) (fun i => w i+z*v i) =
      determinant_budget Y a w+2*(budgetCross Y a w b v*z).re+
        determinant_budget Y b v*Complex.normSq z := by
  unfold determinant_budget budgetCross
  simp only [sq_affine,Finset.sum_add_distrib,← Finset.mul_sum,trace_affine]
  have e : (∑ i, (z*(conj (w i)*v i)).re) =
      (z*(∑ i, conj (w i)*v i)).re := by rw [Finset.mul_sum,re_fin_sum]
  rw [e]
  rw [show (conj (a+z*b)*((concreteComb Y w).trace+z*(concreteComb Y v).trace)).re =
      (conj a*(concreteComb Y w).trace).re
      + Complex.normSq z*(conj b*(concreteComb Y v).trace).re
      + (z*(conj a*(concreteComb Y v).trace+conj (concreteComb Y w).trace*b)).re from by
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,
      Complex.add_im,Complex.normSq_apply]; ring]
  simp only [_root_.add_mul,Complex.add_re,Complex.div_natCast_re,
    Complex.mul_re]
  simp only [Complex.conj_re,Complex.conj_im,Complex.add_im,Complex.div_natCast_im,Complex.mul_im]
  ring

theorem budget_tail (Y : Fin m → CMat n) (v : Fin m → ℂ) :
    determinant_budget Y 0 v = ∑ i, Complex.normSq (v i) := by
  simp [determinant_budget]

theorem budgetCross_tail (Y : Fin (m+1) → CMat n) (a b : ℂ)
    (v : Fin (m+1) → ℂ) (hv : v 0=0) :
    budgetCross Y a (fun i => b*axis 0 i) 0 v =
      conj a*(concreteComb Y v).trace/(n:ℂ) := by
  unfold budgetCross
  have hh : (∑ i, conj (b*axis 0 i)*v i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h : i=0 <;> simp [h,axis,hv]
  rw [hh]
  simp

def circleMatrix (D : CMat n) (θ : ℝ) : CMat n :=
  (Real.cos θ : ℂ) • (1:CMat n) + ((Real.sin θ : ℂ)*Complex.I) • D

def turningMatrix (D : CMat n) (θ : ℝ) : CMat n :=
  ((Real.sin θ : ℂ)*Complex.I) • (1:CMat n) + (Real.cos θ : ℂ) • D

def circleTilt (D : CMat n) (θ : ℝ) : ℝ :=
  2*Real.cos θ*Real.sin θ*(D.trace/(n:ℂ)).im

theorem circleMatrix_eq (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    coeffMatrix Y (Real.cos θ:ℂ) (fun i => ((Real.sin θ:ℂ)*Complex.I)*axis 0 i) =
      circleMatrix (Y 0) θ := by
  rw [coeffMatrix,comboAxis,circleMatrix]

theorem circle_budget (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    determinant_budget Y (Real.cos θ:ℂ) (fun i => ((Real.sin θ:ℂ)*Complex.I)*axis 0 i) =
      1-circleTilt (Y 0) θ := by
  unfold determinant_budget circleTilt
  rw [axis_norm,comboAxis,Matrix.trace_smul,smul_eq_mul]
  simp only [Complex.normSq_ofReal,Complex.normSq_mul,Complex.normSq_I,mul_one,
    Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.div_natCast_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,sub_zero,add_zero,zero_add,mul_one,zero_sub]
  linear_combination Real.cos_sq_add_sin_sq θ

theorem turningMatrix_eq (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    coeffMatrix Y ((Real.sin θ:ℂ)*Complex.I) (fun i => (Real.cos θ:ℂ)*axis 0 i) =
      turningMatrix (Y 0) θ := by
  rw [coeffMatrix,comboAxis,turningMatrix]

theorem turning_budget (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    determinant_budget Y ((Real.sin θ:ℂ)*Complex.I) (fun i => (Real.cos θ:ℂ)*axis 0 i) =
      1+circleTilt (Y 0) θ := by
  unfold determinant_budget circleTilt
  rw [axis_norm,comboAxis,Matrix.trace_smul,smul_eq_mul]
  simp only [Complex.normSq_ofReal,Complex.normSq_I,mul_one,
    map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.mul_re,Complex.mul_im,
    Complex.div_natCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.neg_re,Complex.neg_im,neg_zero,zero_mul,mul_zero,
    sub_zero,add_zero,zero_sub]
  linear_combination Real.cos_sq_add_sin_sq θ

theorem concreteComb_axis (Y : Fin m → CMat n) (i : Fin m) :
    concreteComb Y (axis i) = Y i := by
  simpa only [one_mul,one_smul] using comboAxis Y i 1

theorem concreteComb_add (Y : Fin m → CMat n) (w v : Fin m → ℂ) :
    concreteComb Y (fun i => w i+v i) = concreteComb Y w + concreteComb Y v := by
  simpa only [one_mul,one_smul] using concreteComb_affine Y w v 1

theorem concreteComb_sub (Y : Fin m → CMat n) (w v : Fin m → ℂ) :
    concreteComb Y (fun i => w i-v i) = concreteComb Y w - concreteComb Y v := by
  simpa only [neg_one_mul,neg_one_smul,sub_eq_add_neg] using concreteComb_affine Y w v (-1)

theorem coefficient_parallelogram (v w : Fin m → ℂ) :
    (∑ i, Complex.normSq (v i+w i))+(∑ i, Complex.normSq (v i-w i)) =
      2*((∑ i, Complex.normSq (v i))+(∑ i, Complex.normSq (w i))) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

end
end PPT.Concrete


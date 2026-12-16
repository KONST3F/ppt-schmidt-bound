
import PPT.Concrete.PointwiseTail

/-! Spectral realization of the exact inverse determinant moments. -/
namespace PPT.Concrete

open scoped BigOperators Polynomial ComplexConjugate
open Matrix Polynomial
open PPT.Analytic.DefectConcentration

noncomputable section

variable {n : ℕ}

theorem tilt_list_fin (z : Fin n → ℂ) (θ : ℝ) :
    tiltProd (List.ofFn z) θ = ∏ i, tiltFactor (z i) θ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    change tiltFactor (z 0) θ*tiltProd (List.ofFn (fun i => z i.succ)) θ = _
    rw [ih]

theorem defect_list_fin (z : Fin n → ℂ) :
    defectMass (List.ofFn z) = ∑ i, singleDefect (z i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change singleDefect (z 0)+defectMass (List.ofFn (fun i => z i.succ)) = _
    rw [ih]

theorem defect_list_sq (z : Fin n → ℂ) :
    defectMass (List.ofFn z) = (n:ℝ)-(∑ i, z i*z i).re := by
  rw [defect_list_fin,re_fin_sum]
  simp only [singleDefect,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem spectral_trace_of_char (D : CMat n) (z : Fin n → ℂ)
    (hχ : D.charpoly=∏ i,(X-Polynomial.C (z i))) :
    D.trace = ∑ i, z i := by
  rw [Matrix.trace_eq_sum_roots_charpoly,roots_of_char_product D z hχ]
  rfl

theorem circleMatrix_det_product (D : CMat n) (z : Fin n → ℂ)
    (hχ : D.charpoly=∏ i,(X-Polynomial.C (z i))) (θ : ℝ) :
    (circleMatrix D θ).det = ∏ i, scalarDen (Real.cos θ) (Real.sin θ) (z i) :=
  det_affine_of_char D z hχ (Real.cos θ:ℂ) ((Real.sin θ:ℂ)*Complex.I)

theorem circle_det_nonzero (D : CMat n) (z : Fin n → ℂ)
    (hχ : D.charpoly=∏ i,(X-Polynomial.C (z i))) (hr : ∀ i, (z i).re ≠ 0) (θ : ℝ) :
    (circleMatrix D θ).det ≠ 0 := by
  rw [circleMatrix_det_product D z hχ θ]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
    scalarDen_ne (Real.cos_sq_add_sin_sq θ) (hr i))

theorem inverseTilt_eq_product (hn : 0<n) (D : CMat n) (z : Fin n → ℂ)
    (hχ : D.charpoly=∏ i,(X-Polynomial.C (z i))) (θ : ℝ) :
    inverseTilt n (circleMatrix D θ) (circleTilt D θ) =
      tiltProd (List.ofFn z) θ := by
  rw [tilt_list_fin,inverseTilt,circleMatrix_det_product D z hχ θ,map_prod]
  simp only [tiltFactor,inverseAngular,Finset.prod_mul_distrib,← Real.exp_sum]
  rw [div_eq_mul_inv]
  congr 1
  swap
  · rw [Finset.prod_inv_distrib]
  congr 1
  unfold circleTilt
  rw [Complex.div_natCast_im,spectral_trace_of_char D z hχ]
  have hi : (∑ i, z i).im = ∑ i, (z i).im := map_sum Complex.imLm _ _
  rw [hi]
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [show -(n:ℝ)*(2*Real.cos θ*Real.sin θ*((∑ i, (z i).im)/(n:ℝ))) =
      -(2*Real.cos θ*Real.sin θ)*(∑ i, (z i).im) by field_simp,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem inverseTilt_continuous (hn : 0<n) (D : CMat n) (z : Fin n → ℂ)
    (hχ : D.charpoly=∏ i,(X-Polynomial.C (z i))) (hr : ∀ i, (z i).re ≠ 0) :
    Continuous (fun t => inverseTilt n (circleMatrix D t) (circleTilt D t)) := by
  simp only [inverseTilt_eq_product hn D z hχ]
  apply tiltProd_continuous
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  exact hr i

theorem inverseTilt_moments (hn : 0<n) (D : CMat n) (z : Fin n → ℂ)
    (hχ : D.charpoly=∏ i,(X-Polynomial.C (z i))) (hh : ∀ i, Complex.normSq (z i)≤1)
    (hr : ∀ i, (z i).re ≠ 0) {δ : ℝ} (hd : defectMass (List.ofFn z)=δ) (hd1 : δ<1) :
    let x := Real.sqrt (1-δ)
    avgReal (fun t => inverseTilt n (circleMatrix D t) (circleTilt D t)) ≤ 1/x ∧
      avgReal (fun t => inverseTilt n (circleMatrix D t) (circleTilt D t)^2) ≤ (2-δ)/(2*x^3) := by
  simp only [inverseTilt_eq_product hn D z hχ]
  exact tiltProd_moments (List.ofFn z)
    (fun w hw => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact hh i)
    (fun w hw => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact hr i) hd hd1

theorem spectrum_of_conjugate (D V W : CMat n) (z : Fin n → ℂ)
    (_hVW : V*W=1) (hWV : W*V=1) (hD : D=V*Matrix.diagonal z*W) :
    D.charpoly=∏ i,(X-Polynomial.C (z i)) := by
  rw [hD,Matrix.charpoly_mul_comm (V*Matrix.diagonal z) W,← mul_assoc,hWV,
    one_mul,Matrix.charpoly_diagonal]

end
end PPT.Concrete


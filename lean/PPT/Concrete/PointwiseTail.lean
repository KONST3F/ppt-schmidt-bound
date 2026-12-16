
import PPT.Concrete.BudgetHermitian

/-! The pointwise tail bound from the first three determinant coefficients. -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia
noncomputable section

variable {n m : ℕ}

theorem determinant_hessian_from_bessel (Z : CMat n) (b : ℂ) (η : ℝ) :
    η^2*‖(Z*Z).trace‖ ≤
      avgReal (fun t => Complex.normSq (analyticLine Z b (wave η t))) := by
  let a := Z.trace-b
  let c := a^2-(Z*Z).trace
  have ht := norm_sub_le (a^2) c
  rw [show a^2-c=(Z*Z).trace by dsimp only [c]; ring,Complex.norm_pow] at ht
  have H := mul_le_mul_of_nonneg_left ht (sq_nonneg η)
  have hc : η^2*‖c‖ ≤ 1+(η^4/4)*‖c‖^2 := by
    nlinarith [sq_nonneg (η^2*‖c‖/2-1)]
  have he : η^2*‖(Z*Z).trace‖ ≤
      1+η^2*Complex.normSq a+(η^4/4)*Complex.normSq c := by
    rw [← Complex.sq_norm,← Complex.sq_norm]
    linarith
  exact he.trans (damped_circle_bessel Z b η)

private theorem avgReal_const (c : ℝ) : avgReal (fun _ => c)=c := by
  have h := avgReal_scale c (fun _ => 1)
  simpa only [mul_one,avgReal_one] using h

private theorem analyticLine_circle_continuous (Z : CMat n) (b : ℂ) (η : ℝ) :
    Continuous (fun t => Complex.normSq (analyticLine Z b (wave η t))) := by
  apply Complex.continuous_normSq.comp
  unfold analyticLine
  apply Continuous.mul _ (Complex.continuous_exp.comp (continuous_const.mul (wave_continuous η)))
  apply Continuous.matrix_det
  exact continuous_const.add ((wave_continuous η).smul continuous_const)

theorem tail_self_pointwise (Y : Fin (m+1) → CMat n) (hdisk : DiskTest Y)
    (hn : 0<n) (θ : ℝ) (R : CMat n)
    (hR : circleMatrix (Y 0) θ * R = 1) (hM : (circleMatrix (Y 0) θ).det ≠ 0)
    (v : Fin (m+1) → ℂ) (hv : v 0=0) :
    let M := circleMatrix (Y 0) θ
    let B := concreteComb Y v
    let q := ∑ i, Complex.normSq (v i)
    ‖((R*B)*(R*B)).trace‖ ≤ (n:ℝ)*q*Real.exp 1*inverseTilt n M (circleTilt (Y 0) θ) := by
  let M := circleMatrix (Y 0) θ
  let B := concreteComb Y v
  let q := ∑ i, Complex.normSq (v i)
  let a : ℂ := Real.cos θ
  let b : ℂ := (Real.sin θ : ℂ)*Complex.I
  let w := fun i : Fin (m+1) => b*axis 0 i
  let u := conj a*B.trace/(n:ℂ)
  let z₀ := circleTilt (Y 0) θ
  change ‖((R*B)*(R*B)).trace‖ ≤ (n:ℝ)*q*Real.exp 1*inverseTilt n M z₀
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hq : 0 ≤ q := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  by_cases h : q=0
  · have he (i : Fin (m+1)) : v i = 0 := by
      have hh := Finset.single_le_sum (f:=fun i => Complex.normSq (v i))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      change Complex.normSq (v i)≤q at hh
      rw [h] at hh
      exact Complex.normSq_eq_zero.mp (le_antisymm hh (Complex.normSq_nonneg _))
    simp [q,h,concreteComb_sum,B,he]
  · have hqpos : 0<q := hq.lt_of_ne (Ne.symm h)
    let η := Real.sqrt (1/((n:ℝ)*q))
    have hη : 0≤η := Real.sqrt_nonneg _
    have hηsq : η^2=1/((n:ℝ)*q) := Real.sq_sqrt (by positivity)
    have hrad (t : ℝ) : (n:ℝ)*q*Complex.normSq (wave η t)=1 := by
      rw [← Complex.sq_norm,wave_norm,abs_of_nonneg hη,hηsq]
      field_simp
    have hbud (ζ : ℂ) : determinant_budget Y (a+ζ*0) (fun i => w i+ζ*v i) =
        1-z₀+2*(u*ζ).re+q*Complex.normSq ζ := by
      rw [budget_affine,budget_tail,budgetCross_tail _ _ _ _ hv]
      unfold a w b z₀
      rw [circle_budget]
    have hmat (ζ : ℂ) : coeffMatrix Y (a+ζ*0) (fun i => w i+ζ*v i)=M+ζ • B := by
      rw [coeffMatrix_affine]
      have hB : coeffMatrix Y 0 v=B := by simp [coeffMatrix,B]
      unfold a w b M
      rw [circleMatrix_eq,hB]
    have hbound (t : ℝ) : Complex.normSq (analyticLine (R*B) ((n:ℂ)*u) (wave η t)) ≤
        Real.exp 1*inverseTilt n M z₀ := by
      have hh := determinant_majorant Y hdisk (a+wave η t*0) (fun i => w i+wave η t*v i) hn
      rw [hbud] at hh
      have hh₂ := hh.2
      change ‖(coeffMatrix Y (a+wave η t*0) (fun i => w i+wave η t*v i)).det‖^2 ≤ _ at hh₂
      rw [hmat,Complex.sq_norm] at hh₂
      exact tail_analytic_line n M R B z₀ q u (wave η t) hR hM (hrad t) hh.1 hh₂
    have hav := avgReal_mono (analyticLine_circle_continuous (R*B) ((n:ℂ)*u) η)
      (show Continuous (fun _ : ℝ => Real.exp 1*inverseTilt n M z₀) from continuous_const) hbound
    rw [avgReal_const] at hav
    have hess := (determinant_hessian_from_bessel (R*B) ((n:ℂ)*u) η).trans hav
    rw [hηsq] at hess
    have hs : ‖((R*B)*(R*B)).trace‖ / ((n:ℝ)*q) ≤
        Real.exp 1*inverseTilt n M z₀ := by
      convert hess using 1; ring
    convert (div_le_iff₀ (mul_pos hnR hqpos)).mp hs using 1; ring

def resolventTracePair (R A B : CMat n) := ((R*A)*(R*B)).trace

theorem resolventTracePair_polarize (R A B : CMat n) :
    resolventTracePair R (A+B) (A+B)-resolventTracePair R (A-B) (A-B)=4*resolventTracePair R A B := by
  simp only [resolventTracePair,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.trace_add,Matrix.trace_sub]
  rw [show ((R*B)*(R*A)).trace=((R*A)*(R*B)).trace from Matrix.trace_mul_comm _ _]
  ring

theorem circle_tail_pair (Y : Fin (m+1) → CMat n) (hdisk : DiskTest Y)
    (hn : 0<n) (θ : ℝ) (R : CMat n)
    (hR : circleMatrix (Y 0) θ * R=1) (hM : (circleMatrix (Y 0) θ).det ≠ 0)
    (i j : Fin (m+1)) (hi : i≠0) (hj : j≠0) :
    ‖resolventTracePair R (Y i) (Y j)‖ ≤ Real.exp 1*(n:ℝ)*
      inverseTilt n (circleMatrix (Y 0) θ) (circleTilt (Y 0) θ) := by
  let v := axis i
  let w := axis j
  let Q := fun u : Fin (m+1) → ℂ => ∑ k, Complex.normSq (u k)
  let S := inverseTilt n (circleMatrix (Y 0) θ) (circleTilt (Y 0) θ)
  have hv : v 0=0 := by simp [v,axis,Ne.symm hi]
  have hw : w 0=0 := by simp [w,axis,Ne.symm hj]
  have hplus := tail_self_pointwise Y hdisk hn θ R hR hM (fun k => v k+w k)
    (by rw [hv,hw,add_zero])
  have hminus := tail_self_pointwise Y hdisk hn θ R hR hM (fun k => v k-w k)
    (by rw [hv,hw,sub_zero])
  change ‖resolventTracePair R (concreteComb Y (fun k => v k+w k)) _‖ ≤
    (n:ℝ)*Q (fun k => v k+w k)*Real.exp 1*S at hplus
  change ‖resolventTracePair R (concreteComb Y (fun k => v k-w k)) _‖ ≤
    (n:ℝ)*Q (fun k => v k-w k)*Real.exp 1*S at hminus
  simp only [concreteComb_add,concreteComb_sub,v,w,concreteComb_axis] at hplus hminus
  have ht := (norm_sub_le (resolventTracePair R (Y i+Y j) (Y i+Y j))
    (resolventTracePair R (Y i-Y j) (Y i-Y j))).trans (add_le_add hplus hminus)
  rw [resolventTracePair_polarize,Complex.norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num] at ht
  have hpar : Q (fun k => v k+w k)+Q (fun k => v k-w k)=4 := by
    unfold Q
    rw [coefficient_parallelogram]
    have h1 (k : Fin (m+1)) : (∑ l, Complex.normSq (axis k l))=1 := by
      simpa only [one_mul,Complex.normSq_one] using axis_norm k 1
    rw [h1 i,h1 j]
    norm_num
  have hcalc :
      (n:ℝ)*Q (fun k => v k+w k)*Real.exp 1*S +
      (n:ℝ)*Q (fun k => v k-w k)*Real.exp 1*S = 4*(Real.exp 1*(n:ℝ)*S) := by
    linear_combination ((n:ℝ)*Real.exp 1*S)*hpar
  rw [hcalc] at ht
  linarith

end
end PPT.Concrete


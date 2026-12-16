
import PPT.Concrete.SignedBoundary

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex Metric Set

noncomputable section
set_option maxHeartbeats 1500000

def primitiveChord5 (x : ℝ) : ℝ := if 0≤x then 1-2*x/(3*(1+x)) else (1+x)⁻¹

/-- Retain the real part of the denominator, before summing Fourier modes. -/
theorem inverse_chord5 (q : ℂ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hx : 0≤q.re) :
    ‖(1+(t:ℂ)*q)⁻¹‖ ≤ 1-t*(q.re/(1+q.re)) := by
  let x := q.re
  have hp : 0 < 1+t*x := by nlinarith [mul_nonneg ht.1 hx]
  have hRe : (1+(t:ℂ)*q).re = 1+t*x := by
    simp [x, Complex.mul_re]
  have hN : 1+t*x ≤ ‖1+(t:ℂ)*q‖ :=
    hRe ▸ le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
  have hn : 0<‖1+(t:ℂ)*q‖ := hp.trans_le hN
  rw [norm_inv]
  refine le_trans ((inv_le_inv₀ hn hp).mpr hN) ?_
  rw [inv_eq_one_div,div_le_iff₀ hp]
  have hx1 : 0<1+x := by linarith
  have H := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg x)
  rw [← mul_le_mul_iff_right₀ hx1]
  field_simp [hx1.ne']
  nlinarith [H]

theorem logRemainder_int5 (k : Nat) {q : ℂ} (hq : ‖q‖<1) :
    logRemainder k q = q * ∫ t in (0:ℝ)..1, (-((t:ℂ)*q))^k*(1+(t:ℂ)*q)⁻¹ := by
  let f (z : ℂ) : ℂ := Complex.log (1+z)-Complex.logTaylor (k+1) z
  let f' (z : ℂ) : ℂ := (-z)^k*(1+z)⁻¹
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' (0 + (t:ℂ)*q)) (0 + (t:ℂ)*q) := by
    intro t ht
    rw [zero_add]
    apply Complex.hasDerivAt_log_sub_logTaylor
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_mul,Complex.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (by nlinarith [norm_nonneg q,mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg q)]) hq
  have hcont : ContinuousOn (fun t : ℝ => f' (0+(t:ℂ)*q)) (Icc 0 1) := by
    simp only [zero_add,f']
    exact (Continuous.continuousOn (by fun_prop)).mul <|
      Complex.continuousOn_one_add_mul_inv (mem_slitPlane_of_norm_lt_one hq)
  have hc := intervalIntegral.integral_unitInterval_deriv_eq_sub (z₀:=0) (z₁:=q)
    (by simpa only [real_smul] using hcont) (by simpa only [real_smul] using hd)
  simpa [logRemainder,f,f',Complex.logTaylor_at_zero,smul_eq_mul] using hc.symm

theorem logRemainder_sharp5 (k : Nat) (hk : 1≤k) {q : ℂ} (hq : ‖q‖<1) :
    ‖logRemainder k q‖ ≤ ‖q‖^(k+1)/((k:ℝ)+1)*primitiveChord5 q.re := by
  by_cases hx : 0≤q.re
  · rw [primitiveChord5,ite_eq_left hx,logRemainder_int5 k hq]
    simp_rw [neg_pow (_ * q) k,mul_assoc,intervalIntegral.integral_const_mul,mul_pow,
      mul_comm _ (q^k),mul_assoc,intervalIntegral.integral_const_mul,norm_mul,norm_pow,
      norm_neg,norm_one,one_pow,one_mul,← mul_assoc,← pow_succ']
    rw [div_eq_mul_inv,mul_assoc]
    gcongr _ * ?_
    let x := q.re
    let a := x/(1+x)
    have hx1 : 0<1+x := by dsimp [x]; linarith
    have hkn : (1:ℝ)≤k := by exact_mod_cast hk
    have ha : 0≤a := div_nonneg hx hx1.le
    have hc : ‖∫ t in (0:ℝ)..1, (t:ℂ)^k*(1+(t:ℂ)*q)⁻¹‖ ≤
        ∫ t in (0:ℝ)..1, t^k*(1-t*a) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards with t ht
      rw [norm_mul,norm_pow,Complex.norm_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_left (inverse_chord5 q ⟨ht.1.le,ht.2⟩ hx)
        (pow_nonneg ht.1.le _)
    have hm : (∫ t in (0:ℝ)..1, t^k*(1-t*a))=((k:ℝ)+1)⁻¹-a/((k:ℝ)+2) := by
      simp_rw [show ∀ t : ℝ, t^k*(1-t*a)=t^k-t^(k+1)*a by intro t; rw [pow_succ]; ring]
      rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_mul_const,integral_pow,integral_pow]
      push_cast
      simp only [one_pow,zero_pow (show k+1≠0 by omega),zero_pow (show k+1+1≠0 by omega),
        sub_zero,one_div]
      ring
    rw [hm] at hc
    refine le_trans hc ?_
    have hrel : (2*(a:ℝ)/3)/((k:ℝ)+1) ≤ a/((k:ℝ)+2) := by
      have h1 : (0:ℝ)<(k:ℝ)+1 := by linarith
      have h2 : (0:ℝ)<(k:ℝ)+2 := by linarith
      apply (div_le_div_iff₀ h1 h2).mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hkn)]
    change ((k:ℝ)+1)⁻¹-a/((k:ℝ)+2) ≤ ((k:ℝ)+1)⁻¹*(1-2*x/(3*(1+x)))
    have he : 2*x/(3*(1+x))=2*a/3 := by unfold a; field_simp [hx1.ne']
    rw [he]
    rw [mul_sub,mul_one]
    apply sub_le_sub_left
    simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hrel
  · have hn := lt_of_not_ge hx
    have hR := logRemainder_bound k hq
    have he : segmentGap q = 1+q.re := min_eq_right (by linarith)
    rw [he] at hR
    rw [primitiveChord5,ite_eq_right hx]
    push_cast at hR
    rw [div_eq_mul_inv,mul_inv_rev] at hR
    simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hR

#print axioms inverse_chord5
#print axioms logRemainder_sharp5
end
end PPT.Concrete


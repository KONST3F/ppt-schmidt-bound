import PPT.Concrete.Scalars
import PPT.Finite.CircleUniform
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section
set_option maxHeartbeats 1200000

def logRemainder (k : Nat) (q : ℂ) : ℂ :=
  Complex.log (1+q)-Complex.logTaylor (k+1) q

theorem logRemainder_deriv (k : Nat) {q : ℂ} (h : ‖q‖<1) :
    HasDerivAt (logRemainder k) ((-q)^k/(1+q)) q := by
  unfold logRemainder
  rw [div_eq_mul_inv]
  exact Complex.hasDerivAt_log_sub_logTaylor k (mem_slitPlane_of_norm_lt_one h)

theorem logRemainder_zero (k : Nat) : logRemainder k 0=0 := by
  simp [logRemainder,Complex.logTaylor_at_zero]

/-- The denominator controls only the real part along the segment. -/
def segmentGap (q : ℂ) : ℝ := min 1 (1+q.re)

theorem segmentGap_pos {q : ℂ} (hq : ‖q‖<1) : 0 < segmentGap q := by
  unfold segmentGap
  refine lt_min zero_lt_one ?_
  have h := abs_re_le_norm q
  linarith [neg_abs_le q.re]

theorem seg_real_bound (q : ℂ) {t : ℝ} (ht : t∈Icc 0 1) :
    segmentGap q ≤ (1+(t:ℂ)*q).re := by
  unfold segmentGap
  simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rcases le_or_gt 0 q.re with h | h
  · have := mul_nonneg ht.1 h
    linarith [min_le_left (1:ℝ) (1+q.re)]
  · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h.le
    linarith [min_le_right (1:ℝ) (1+q.re)]

theorem logRemainder_bound (k : Nat) {q : ℂ} (hq : ‖q‖<1) :
    ‖logRemainder k q‖ ≤ ‖q‖^(k+1)/((k+1:ℕ)*(segmentGap q)) := by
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
  have he : f q = q * ∫ t in (0:ℝ)..1, (-((t:ℂ)*q))^k*(1+(t:ℂ)*q)⁻¹ := by
    have hc := intervalIntegral.integral_unitInterval_deriv_eq_sub (z₀:=0) (z₁:=q)
      (by simpa only [real_smul] using hcont) (by simpa only [real_smul] using hd)
    simpa [f,f',Complex.logTaylor_at_zero,smul_eq_mul] using hc.symm
  have hg := segmentGap_pos hq
  have help : IntervalIntegrable (fun t : ℝ => t^k * (segmentGap q)⁻¹) MeasureTheory.volume 0 1 :=
    IntervalIntegrable.mul_const (Continuous.intervalIntegrable (by fun_prop) 0 1) _
  change ‖f q‖ ≤ _
  rw [he]
  simp_rw [neg_pow (_ * q) k,mul_assoc,intervalIntegral.integral_const_mul,mul_pow,
    mul_comm _ (q^k),mul_assoc,intervalIntegral.integral_const_mul,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul,← mul_assoc,← pow_succ']
  rw [div_eq_mul_inv,mul_inv_rev]
  gcongr _ * ?_
  calc ‖∫ t in (0:ℝ)..1, (t:ℂ)^k*(1+(t:ℂ)*q)⁻¹‖
      ≤ ∫ t in (0:ℝ)..1, t^k*(segmentGap q)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ help
          filter_upwards with t ⟨hl,hu⟩
          rw [norm_mul,norm_inv,norm_pow,Complex.norm_of_nonneg hl.le]
          gcongr
          exact le_trans (seg_real_bound q ⟨hl.le,hu⟩)
            (le_trans (le_abs_self _) (abs_re_le_norm _))
      _ = (segmentGap q)⁻¹ * ((k:ℝ)+1)⁻¹ := by
          rw [intervalIntegral.integral_mul_const,mul_comm,integral_pow]
          simp [one_div]
  norm_cast

def primitive (e : Bool) (k : Nat) (lam : ℂ) : ℂ :=
  (-2*signK e)*logRemainder k (cayley (signK e*lam))

theorem primitive_deriv (e : Bool) (k : Nat) {lam : ℂ}
    (h : 0 < (signK e*lam).re) :
    HasDerivAt (primitive e k) (PPT.Finite.Phase.coefficient e lam 1 k) lam := by
  let z := signK e*lam
  let q := cayley z
  have hden : 1+z ≠ 0 := signed_den complexCoordinates z h
  have hc : Complex.normSq q<1 := by
    have hh := signed_cayley complexCoordinates z h
    simpa only [complexCoordinates,square_complex,Complex.ofReal_re] using hh
  have hq : ‖q‖<1 := by
    rw [Complex.normSq_eq_norm_sq] at hc
    nlinarith [norm_nonneg q]
  have hd : HasDerivAt (fun v : ℂ => cayley (signK e*v)) (-2*signK e/(1+z)^2) lam := by
    have hv := (hasDerivAt_id' lam).const_mul (signK e)
    have h1 := (hasDerivAt_const lam (1:ℂ)).sub hv
    have h2 := hv.const_add 1
    convert h1.div h2 hden using 1
    · rfl
    · change -2*signK e/(1+z)^2 =
        ((0-signK e*1)*(1+z)-(1-z)*(signK e*1))/(1+z)^2
      ring
  have ha := ((logRemainder_deriv k hq).comp lam hd).const_mul (-2*signK e)
  have he : 1+q ≠ 0 := by
    intro hx
    have hh := cayley_num z hden
    rw [hx,mul_zero] at hh
    exact two_ne_zero hh.symm
  have hs : (signK e:ℂ)^2=1 := by cases e <;> simp [signK]
  have hh : (1+z)*(1+q)=2 := cayley_num z hden
  change HasDerivAt (primitive e k) _ lam at ha
  have hrel : (-2*signK e)*(((-q)^k/(1+q))*(-2*signK e/(1+z)^2)) =
      PPT.Finite.Phase.coefficient e lam 1 k := by
    unfold PPT.Finite.Phase.coefficient
    change _ = (-q)^k*1*(1+q)
    field_simp [he,hden]
    linear_combination 4*((-q)^k)*(hs) - ((-q)^k)*((1+z)*(1+q)+2)*hh
  exact hrel ▸ ha

end
end PPT.Concrete

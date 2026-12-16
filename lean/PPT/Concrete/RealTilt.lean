import PPT.Concrete.OrdinaryAngles

/-! A pointwise bound on the symmetrized exponential tilt. -/
namespace PPT.Concrete

open Set
open scoped Real
noncomputable section

private theorem sinh_deriv (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  rw [show Real.sinh = (fun t => (Real.exp t-Real.exp (-t))/2) from funext Real.sinh_eq, Real.cosh_eq]
  convert ((Real.hasDerivAt_exp x).sub
    ((Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg))).div_const 2 using 1
  · funext t
    simp only [Pi.sub_apply, Function.comp_apply]
  · ring

private theorem cosh_deriv (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  rw [show Real.cosh = (fun t => (Real.exp t+Real.exp (-t))/2) from funext Real.cosh_eq, Real.sinh_eq]
  convert ((Real.hasDerivAt_exp x).add
    ((Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg))).div_const 2 using 1
  · funext t
    simp only [Pi.add_apply, Function.comp_apply]
  · ring

private theorem cosh_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    Real.cosh x ≤ 5/4 := by
  have he : Real.exp x ≤ 2 := (Real.exp_bound_div_one_sub_of_interval h0 (by linarith)).trans
    ((div_le_iff₀ (by linarith : 0 < 1-x)).mpr (by linarith))
  have hl : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr h0
  have hp := Real.exp_pos x
  have hq := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (show 0 ≤ Real.exp x - 1/2 by linarith)
  rw [Real.cosh_eq, Real.exp_neg]
  have hs : Real.exp x + (Real.exp x)⁻¹ = (Real.exp x ^ 2 + 1)/Real.exp x := by
    field_simp
  rw [hs,div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hp]
  nlinarith

private theorem sinh_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    Real.sinh x ≤ (5/4)*x := by
  rcases eq_or_lt_of_le h0 with rfl | hx
  · simp
  obtain ⟨c,hc,h⟩ := exists_deriv_eq_slope Real.sinh hx
    Real.continuous_sinh.continuousOn (fun t _ => (sinh_deriv t).differentiableAt.differentiableWithinAt)
  rw [(sinh_deriv c).deriv, Real.sinh_zero, sub_zero, sub_zero] at h
  have hh := cosh_small hc.1.le (hc.2.le.trans h1)
  exact (div_le_iff₀ hx).mp (h.symm.trans_le hh)

private theorem cosh_quadratic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    Real.cosh x ≤ 1 + (5/8)*x^2 := by
  rcases eq_or_lt_of_le h0 with rfl | hx
  · simp
  let g : ℝ → ℝ := fun t => (5/8)*t^2 - Real.cosh t
  have hg (t : ℝ) : HasDerivAt g ((5/4)*t - Real.sinh t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (5/8 : ℝ)).sub (cosh_deriv t) using 1
    · funext y
      simp only [g, Pi.sub_apply, Pi.pow_apply, id_eq]
    · norm_num [id]
      ring
  obtain ⟨c,hc,h⟩ := exists_deriv_eq_slope g hx
    (continuous_const.mul (continuous_id.pow 2) |>.sub Real.continuous_cosh |>.continuousOn)
    (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
  rw [(hg c).deriv] at h
  have hs := sinh_small hc.1.le (hc.2.le.trans h1)
  have he : 0 ≤ (g x-g 0)/(x-0) := h ▸ sub_nonneg.mpr hs
  have hd : 0 ≤ g x-g 0 := by
    simpa using (le_div_iff₀ (by linarith : 0 < x-0)).mp he
  dsimp [g] at hd
  norm_num at hd
  linarith

def expTilt (z : ℝ) : ℝ := (1+z)^2 * Real.exp (4*z)

private theorem even_tilt_nonnegative {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1/8) :
    (expTilt z+expTilt (-z))/2 ≤ 1+22*z^2 := by
  have hcosh := cosh_quadratic (x:=4*z) (by linarith) (by linarith)
  have hsinh := sinh_small (x:=4*z) (by linarith) (by linarith)
  have hc : Real.cosh (4*z) ≤ 1+10*z^2 := by nlinarith
  have hs : Real.sinh (4*z) ≤ 5*z := by linarith
  calc
    (expTilt z+expTilt (-z))/2 = (1+z^2)*Real.cosh (4*z)+2*z*Real.sinh (4*z) := by
      unfold expTilt
      rw [Real.cosh_eq,Real.sinh_eq,mul_neg]
      ring
    _ ≤ (1+z^2)*(1+10*z^2)+2*z*(5*z) := add_le_add
      (mul_le_mul_of_nonneg_left hc (by positivity)) (mul_le_mul_of_nonneg_left hs (by positivity))
    _ ≤ 1+22*z^2 := by
      have hb : z^2 ≤ (1/8:ℝ)^2 := sq_le_sq' (by linarith) h1
      have hh := mul_le_mul_of_nonneg_right (show 10*z^2 ≤ 1 by linarith) (sq_nonneg z)
      nlinarith

theorem expTilt_even_bound (z : ℝ) (hz : |z| ≤ 1/8) :
    (expTilt z+expTilt (-z))/2 ≤ 1+22*z^2 := by
  rcases le_total 0 z with h|h
  · exact even_tilt_nonnegative h (by simpa [abs_of_nonneg h] using hz)
  · simpa only [neg_neg, add_comm (expTilt (-z)), neg_sq] using
      even_tilt_nonnegative (neg_nonneg.mpr h) (by simpa [abs_of_nonpos h] using hz)

/-- The first sine harmonic in the angular-square tilt. -/
def angleTilt (b t : ℝ) : ℝ := 2*Real.cos t*Real.sin t*b

theorem angleTilt_neg (b t : ℝ) : angleTilt b (-t) = -angleTilt b t := by
  unfold angleTilt
  rw [Real.cos_neg,Real.sin_neg]
  ring

theorem angleTilt_abs_le (b t : ℝ) : |angleTilt b t| ≤ |b| := by
  have he : angleTilt b t = Real.sin (2*t)*b := by
    rw [angleTilt,Real.sin_two_mul]
    ring
  rw [he,abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (x:=2*t)) (abs_nonneg b)

private theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avgReal (fun t => f t+g t) = avgReal f+avgReal g := by
  unfold avgReal
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),mul_add]

private theorem avg_scale (c : ℝ) (f : ℝ → ℝ) :
    avgReal (fun t => c*f t) = c*avgReal f := by
  unfold avgReal
  rw [intervalIntegral.integral_const_mul]
  ring

theorem avgReal_angleTilt (b : ℝ) : avgReal (angleTilt b) = 0 := by
  have h := avgReal_reflect (angleTilt b)
  rw [show (fun t => angleTilt b (-t)) = (fun t => (-1:ℝ)*angleTilt b t) by
    funext t; simp [angleTilt_neg],avg_scale,neg_one_mul] at h
  linarith

theorem avgReal_angleTilt_sq (b : ℝ) :
    avgReal (fun t => (angleTilt b t)^2) = b^2/2 := by
  rw [show (fun t => (angleTilt b t)^2) = (fun t => (4*b^2)*(Real.sin t^2*Real.cos t^2)) by
    funext t; unfold angleTilt; ring]
  unfold avgReal
  have hs : Real.sin (4*Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  have hn : Real.sin (4*(-Real.pi)) = 0 := by rw [mul_neg,Real.sin_neg,hs,neg_zero]
  rw [intervalIntegral.integral_const_mul,integral_sin_sq_mul_cos_sq,hs,hn]
  field_simp [Real.pi_ne_zero]
  ring

/-- The numerical (11b^2) tilt loss, for the ordinary circle integral. -/
theorem avgReal_expTilt_bound (b : ℝ) (hb : |b| ≤ 1/8) :
    avgReal (fun t => (1+angleTilt b t)^2 * Real.exp (4*angleTilt b t)) ≤ 1+11*b^2 := by
  let f : ℝ → ℝ := fun t => expTilt (angleTilt b t)
  have hz : Continuous (angleTilt b) := by unfold angleTilt; fun_prop
  have hf : Continuous f := by unfold f expTilt; fun_prop
  have hg : Continuous (fun t => f (-t)) := hf.comp continuous_neg
  have hdom (t : ℝ) : (1/2:ℝ)*(f t+f (-t)) ≤ 1+22*(angleTilt b t)^2 := by
    have hh := expTilt_even_bound (angleTilt b t) ((angleTilt_abs_le b t).trans hb)
    simpa only [f,angleTilt_neg,one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv] using hh
  have hav := avgReal_mono (f:=fun t => (1/2:ℝ)*(f t+f (-t)))
    (g:=fun t => 1+22*(angleTilt b t)^2) (continuous_const.mul (hf.add hg))
    (continuous_const.add (continuous_const.mul (hz.pow 2))) hdom
  rw [avg_scale,avg_add hf hg,avgReal_reflect,avg_add (f:=fun _ => (1:ℝ))
    (g:=fun t => 22*(angleTilt b t)^2) continuous_const (continuous_const.mul (hz.pow 2)),avgReal_one,avg_scale,avgReal_angleTilt_sq] at hav
  change avgReal f ≤ 1+11*b^2
  linarith

end
end PPT.Concrete



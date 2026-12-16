import PPT.Concrete.RealTilt

/-! The same tilt loss on the full finite-dimension radius, up to 31/100. -/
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


private theorem derivative_compare (f g f' g' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    {x : ℝ} (hx : 0 ≤ x) (h0 : f 0 ≤ g 0)
    (hd : ∀ t, 0 ≤ t → t ≤ x → f' t ≤ g' t) : f x ≤ g x := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · exact h0
  let q := fun t => g t - f t
  have hq t : HasDerivAt q (g' t-f' t) t := (hg t).sub (hf t)
  have hc : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope q hx0 hc.continuousOn
    (fun t _ => (hq t).differentiableAt.differentiableWithinAt)
  rw [(hq t).deriv] at he
  have hsign : 0 ≤ (q x-q 0)/(x-0) := he ▸ sub_nonneg.mpr (hd t ht.1.le ht.2.le)
  have hh : 0 ≤ q x-q 0 := by
    simpa using (le_div_iff₀ (by linarith : 0 < x-0)).mp hsign
  dsimp [q] at hh
  linarith

private theorem cosh_coarse {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.cosh x ≤ 3 := by
  have he : Real.exp (x/4) ≤ 100/69 :=
    (Real.exp_bound_div_one_sub_of_interval (by linarith : 0 ≤ x/4) (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-x/4)).mpr (by linarith))
  have hExp : Real.exp x ≤ (100/69:ℝ)^4 := by
    rw [show x = (4:ℕ)*(x/4) by push_cast; ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he 4
  have hn : Real.exp (-x) ≤ 1 := by simpa using Real.exp_le_exp.mpr (show -x≤0 by linarith)
  rw [Real.cosh_eq]
  norm_num at hExp
  linarith

private def cPoly (a b c x : ℝ) : ℝ := 1+a*x^2+b*x^4+c*x^6
private def sPoly (a b c d x : ℝ) : ℝ := a*x+b*x^3+c*x^5+d*x^7

private theorem cPoly_deriv (a b c x : ℝ) :
    HasDerivAt (cPoly a b c) (2*a*x+4*b*x^3+6*c*x^5) x := by
  have hh := ((((hasDerivAt_const x (1:ℝ)).add (((hasDerivAt_id x).pow 2).const_mul a)).add
    (((hasDerivAt_id x).pow 4).const_mul b)).add (((hasDerivAt_id x).pow 6).const_mul c))
  convert hh using 1
  · funext y
    simp [cPoly,Pi.pow_apply]
  · norm_num [id]
    ring

private theorem sPoly_deriv (a b c d x : ℝ) :
    HasDerivAt (sPoly a b c d) (a+3*b*x^2+5*c*x^4+7*d*x^6) x := by
  have hh := ((((hasDerivAt_id x).const_mul a).add (((hasDerivAt_id x).pow 3).const_mul b)).add
    (((hasDerivAt_id x).pow 5).const_mul c)).add (((hasDerivAt_id x).pow 7).const_mul d)
  convert hh using 1
  · funext y
    simp [sPoly,Pi.pow_apply]
  · norm_num [id]
    ring

private theorem lift_sinh (a b c : ℝ)
    (h : ∀ x, 0 ≤ x → x ≤ 31/25 → Real.cosh x ≤ cPoly a b c x)
    (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.sinh x ≤ sPoly 1 (a/3) (b/5) (c/7) x := by
  apply derivative_compare _ _ Real.cosh _ sinh_deriv (sPoly_deriv 1 (a/3) (b/5) (c/7)) h0 (by simp [sPoly])
  intro t ht0 ht1
  have hh := h t ht0 (ht1.trans h1)
  convert hh using 1
  unfold cPoly
  ring

private theorem lift_cosh (a b c : ℝ)
    (h : ∀ x, 0 ≤ x → x ≤ 31/25 → Real.sinh x ≤ sPoly a b c 0 x)
    (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.cosh x ≤ cPoly (a/2) (b/4) (c/6) x := by
  apply derivative_compare _ _ Real.sinh _ cosh_deriv (cPoly_deriv (a/2) (b/4) (c/6)) h0 (by simp [cPoly])
  intro t ht0 ht1
  have hh := h t ht0 (ht1.trans h1)
  convert hh using 1
  unfold sPoly
  ring

private theorem sinh_initial (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.sinh x ≤ sPoly 3 0 0 0 x :=
  derivative_compare _ _ Real.cosh _ sinh_deriv (sPoly_deriv 3 0 0 0) h0 (by simp [sPoly])
    (fun t ht0 ht1 => by simpa using cosh_coarse ht0 (ht1.trans h1))

private theorem cosh2 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.cosh x ≤ cPoly (3/2) 0 0 x := by
  simpa only [zero_div] using lift_cosh 3 0 0 sinh_initial x h0 h1

private theorem sinh3 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.sinh x ≤ sPoly 1 (1/2) 0 0 x := by
  convert lift_sinh (3/2) 0 0 cosh2 x h0 h1 using 1
  norm_num

private theorem cosh4 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.cosh x ≤ cPoly (1/2) (1/8) 0 x := by
  convert lift_cosh 1 (1/2) 0 sinh3 x h0 h1 using 1
  norm_num

private theorem sinh5 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.sinh x ≤ sPoly 1 (1/6) (1/40) 0 x := by
  convert lift_sinh (1/2) (1/8) 0 cosh4 x h0 h1 using 1
  norm_num

private theorem cosh6 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.cosh x ≤ cPoly (1/2) (1/24) (1/240) x := by
  convert lift_cosh 1 (1/6) (1/40) sinh5 x h0 h1 using 1
  norm_num

private theorem sinh7 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 31/25) :
    Real.sinh x ≤ sPoly 1 (1/6) (1/120) (1/1680) x := by
  convert lift_sinh (1/2) (1/24) (1/240) cosh6 x h0 h1 using 1
  norm_num

private theorem cosh_for_wide {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 31/100) :
    Real.cosh (4*z) ≤ 1+(46/5)*z^2 := by
  have hc := cosh6 (4*z) (by linarith) (by linarith)
  unfold cPoly at hc
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h4 := pow_le_pow_left₀ h0 h1 4
  have hn : (8/1:ℝ)+(32/3)*z^2+(256/15)*z^4 ≤ 46/5 := by
    norm_num at h2 h4 ⊢
    linarith
  have hp := mul_le_mul_of_nonneg_right hn (sq_nonneg z)
  nlinarith

private theorem sinh_for_wide {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 31/100) :
    Real.sinh (4*z) ≤ (26/5)*z := by
  have hs := sinh7 (4*z) (by linarith) (by linarith)
  unfold sPoly at hs
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h4 := pow_le_pow_left₀ h0 h1 4
  have h6 := pow_le_pow_left₀ h0 h1 6
  have hn : (4:ℝ)+(32/3)*z^2+(128/15)*z^4+(1024/105)*z^6 ≤ 26/5 := by
    norm_num at h2 h4 h6 ⊢
    linarith
  have hp := mul_le_mul_of_nonneg_right hn h0
  nlinarith

private theorem even_tilt_wide_nonnegative {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 31/100) :
    (expTilt z+expTilt (-z))/2 ≤ 1+22*z^2 := by
  calc
    (expTilt z+expTilt (-z))/2 = (1+z^2)*Real.cosh (4*z)+2*z*Real.sinh (4*z) := by
      unfold expTilt
      rw [Real.cosh_eq, Real.sinh_eq,mul_neg]
      ring
    _ ≤ (1+z^2)*(1+(46/5)*z^2)+2*z*((26/5)*z) := add_le_add
      (mul_le_mul_of_nonneg_left (cosh_for_wide h0 h1) (by positivity))
      (mul_le_mul_of_nonneg_left (sinh_for_wide h0 h1) (by positivity))
    _ ≤ 1+22*z^2 := by
      have hh := pow_le_pow_left₀ h0 h1 2
      have hp := mul_le_mul_of_nonneg_right (show (46/5)*z^2 ≤ (7/5:ℝ) by nlinarith)
        (sq_nonneg z)
      nlinarith

theorem expTilt_even_bound_wide (z : ℝ) (hz : |z| ≤ 31/100) :
    (expTilt z+expTilt (-z))/2 ≤ 1+22*z^2 := by
  rcases le_total 0 z with h|h
  · exact even_tilt_wide_nonnegative h (by simpa [abs_of_nonneg h] using hz)
  · simpa only [neg_neg,add_comm (expTilt (-z)),neg_sq] using
      even_tilt_wide_nonnegative (neg_nonneg.mpr h) (by simpa [abs_of_nonpos h] using hz)

private theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avgReal (fun t => f t+g t) = avgReal f+avgReal g := by
  unfold avgReal
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),mul_add]

private theorem avg_scale (c : ℝ) (f : ℝ → ℝ) :
    avgReal (fun t => c*f t) = c*avgReal f := by
  unfold avgReal
  rw [intervalIntegral.integral_const_mul]
  ring


/-- The numerical (11b^2) tilt loss, for the ordinary circle integral. -/
theorem avgReal_expTilt_bound_strong (b : ℝ) (hb : |b| ≤ 31/100) :
    avgReal (fun t => (1+angleTilt b t)^2 * Real.exp (4*angleTilt b t)) ≤ 1+11*b^2 := by
  let f : ℝ → ℝ := fun t => expTilt (angleTilt b t)
  have hz : Continuous (angleTilt b) := by unfold angleTilt; fun_prop
  have hf : Continuous f := by unfold f expTilt; fun_prop
  have hg : Continuous (fun t => f (-t)) := hf.comp continuous_neg
  have hdom (t : ℝ) : (1/2:ℝ)*(f t+f (-t)) ≤ 1+22*(angleTilt b t)^2 := by
    have hh := expTilt_even_bound_wide (angleTilt b t) ((angleTilt_abs_le b t).trans hb)
    simpa only [f,angleTilt_neg,one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv] using hh
  have hav := avgReal_mono (f:=fun t => (1/2:ℝ)*(f t+f (-t)))
    (g:=fun t => 1+22*(angleTilt b t)^2) (continuous_const.mul (hf.add hg))
    (continuous_const.add (continuous_const.mul (hz.pow 2))) hdom
  rw [avg_scale,avg_add hf hg,avgReal_reflect,avg_add (f:=fun _ => (1:ℝ))
    (g:=fun t => 22*(angleTilt b t)^2) continuous_const (continuous_const.mul (hz.pow 2)),avgReal_one,avg_scale,avgReal_angleTilt_sq] at hav
  change avgReal f ≤ 1+11*b^2
  linarith


theorem avgReal_expTilt_bound_wide (b : ℝ) (hb : |b| ≤ 3/10) :
    avgReal (fun t => (1+angleTilt b t)^2 * Real.exp (4*angleTilt b t)) ≤ 1+11*b^2 :=
  avgReal_expTilt_bound_strong b (hb.trans (by norm_num))

end
end PPT.Concrete



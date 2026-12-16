import PPT.Concrete.OrdinaryAngles
import PPT.Concrete.LinearTiltError
import PPT.Concrete.AnalyticScalars

/-! Exact single-resolvent integrals and scalar concentration data. -/

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open PPT.Inertia PPT.Analytic.DefectConcentration
noncomputable section

def inverseAngular (z : ℂ) (t : ℝ) :=
  (Complex.normSq (scalarDen (Real.cos t) (Real.sin t) z))⁻¹

def singleDefect (z : ℂ) := 1-(z*z).re

theorem singleDefect_eq (z : ℂ) :
    singleDefect z = 1-Complex.normSq z+2*z.im^2 := by
  unfold singleDefect
  simp [Complex.mul_re,Complex.normSq_apply]
  ring

theorem angularDenNorm (a s : ℝ) (z : ℂ) (h : a^2+s^2=1) :
    Complex.normSq (scalarDen a s z) = 1-s^2*(1-Complex.normSq z)-2*a*s*z.im := by
  unfold scalarDen
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  linear_combination h

theorem inverseAngular_continuous (z : ℂ) (hz : z.re ≠ 0) : Continuous (inverseAngular z) := by
  unfold inverseAngular
  apply Continuous.inv₀
  · apply Complex.continuous_normSq.comp
    unfold scalarDen
    fun_prop
  · intro t
    exact (Complex.normSq_pos.mpr (scalarDen_ne (Real.cos_sq_add_sin_sq t) hz)).ne'

theorem ordinary_res_eq (z : ℂ) (t : ℝ) :
    ordinaryAngles.res z t = (scalarDen (Real.cos t) (Real.sin t) z)⁻¹ := by
  rfl

theorem ordinary_rot_eq (z : ℂ) (t : ℝ) :
    ordinaryAngles.rot z t = scalarTurn (Real.cos t) (Real.sin t) z := by
  rfl

theorem single_inverse_moments (z : ℂ) (hx : 0 < z.re) :
    z.re*avgReal (inverseAngular z)=1 ∧
    2*z.re^3*avgReal (fun t => inverseAngular z t ^ 2)=1+Complex.normSq z := by
  let L := complexCoordinates
  have hs : Angles.Side L true z := hx
  have h := ordinaryAngles.cleared_exchange L realArch hs hs
  have hr (t : ℝ) :
      PPT.bar (ordinaryAngles.res z t)*ordinaryAngles.res z t = ((inverseAngular z t):ℂ) := by
    rw [mul_comm]
    change PPT.Trace.sq (ordinaryAngles.res z t) = _
    rw [square_complex,ordinary_res_eq,Complex.normSq_inv]
    rfl
  rw [funext hr,ordinary_average_real (inverseAngular_continuous z hx.ne')] at h
  have hs₁ : PPT.bar z+z = ((2*z.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp [bar_complex,two_mul]
  rw [hs₁,show (PPT.Bridge.Harmonics.signK true:ℂ)+PPT.Bridge.Harmonics.signK true=2 by
    simp [PPT.Bridge.Harmonics.signK]; norm_num] at h
  have he := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,zero_mul,sub_zero] at he
  constructor
  · linarith
  · have hh := ordinaryAngles.real_fourth L realArch hs
    have hr₂ (t : ℝ) :
        PPT.Trace.sq (ordinaryAngles.res z t*ordinaryAngles.res z t) =
          ((inverseAngular z t ^ 2:ℝ):ℂ) := by
      rw [square_complex,Complex.normSq_mul,ordinary_res_eq,Complex.normSq_inv,pow_two]
      rfl
    rw [funext hr₂,ordinary_average_real (f:=fun t => inverseAngular z t ^ 2) ((inverseAngular_continuous z hx.ne').pow 2)] at hh
    change 2*(magnitude z.re)^3*(↑(avgReal (fun t => inverseAngular z t ^ 2)):ℂ).re =
        1+(PPT.Trace.sq z).re at hh
    rwa [magnitude,ite_eq_right (not_lt_of_ge hx.le),square_complex,Complex.ofReal_re,Complex.ofReal_re] at hh

def concentrated (z : ℂ) (δ : ℝ) : ℂ :=
  ⟨Real.sqrt (1-δ*(1+(1-Complex.normSq z)/singleDefect z)/2),
   Real.sqrt (δ/singleDefect z)*z.im⟩

theorem concentrated_spec {z : ℂ} {δ : ℝ}
    (hd : 0 < singleDefect z) (hdδ : singleDefect z ≤ δ) (hd1 : δ < 1)
    (hn : Complex.normSq z ≤ 1) :
    let Z := concentrated z δ
    let h := 1-Complex.normSq z
    let u := h/singleDefect z
    0 < Z.re ∧ (Z.re)^2 = 1-δ*(1+u)/2 ∧
      Z.im^2 = δ*(1-u)/2 ∧ Complex.normSq Z = 1-δ*u ∧ singleDefect Z = δ := by
  let Z := concentrated z δ
  let h := 1-Complex.normSq z
  let u := h/singleDefect z
  have h0 : 0 ≤ h := by dsimp [h]; linarith
  have hu : 0 ≤ u := div_nonneg h0 hd.le
  have hu1 : u ≤ 1 := by
    apply (div_le_one hd).mpr
    rw [singleDefect_eq]
    dsimp [h]
    nlinarith
  have hδ : 0 < δ := lt_of_lt_of_le hd hdδ
  have hp := mul_le_mul_of_nonneg_left (show 1+u ≤ 2 by linarith) hδ.le
  have hx : 0 < 1-δ*(1+u)/2 := by linarith
  have hy : 0 ≤ δ/singleDefect z := div_nonneg hδ.le hd.le
  have hX : Z.re^2 = 1-δ*(1+u)/2 := Real.sq_sqrt hx.le
  have hY : Z.im^2 = δ*(1-u)/2 := by
    show (Real.sqrt (δ/singleDefect z)*z.im)^2=_
    rw [mul_pow,Real.sq_sqrt hy]
    have H := singleDefect_eq z
    unfold u h
    field_simp [hd.ne']
    linarith
  refine ⟨Real.sqrt_pos.mpr hx,hX,hY,?_,?_⟩
  · rw [Complex.normSq_apply]
    have e₁ : Z.re*Z.re=Z.re^2 := by ring
    have e₂ : Z.im*Z.im=Z.im^2 := by ring
    rw [e₁,e₂,hX,hY]
    ring
  · unfold singleDefect
    rw [Complex.mul_re]
    have e₁ : Z.re*Z.re=Z.re^2 := by ring
    have e₂ : Z.im*Z.im=Z.im^2 := by ring
    rw [e₁,e₂,hX,hY]
    ring

/-- After putting the entire defect budget on one spectral point, its
first and second inverse moments have the common envelopes in (8). -/
theorem concentrated_moments {z : ℂ} {δ : ℝ}
    (hd : 0 < singleDefect z) (hdδ : singleDefect z ≤ δ) (hd1 : δ < 1)
    (hn : Complex.normSq z ≤ 1) :
    let x := Real.sqrt (1-δ)
    let Z := concentrated z δ
    x * avgReal (inverseAngular Z) ≤ 1 ∧
      avgReal (fun t => inverseAngular Z t ^ 2) ≤ (2-δ)/(2*x^3) := by
  let x := Real.sqrt (1-δ)
  let Z := concentrated z δ
  obtain ⟨hz,hR,hI,hN,hD⟩ := concentrated_spec hd hdδ hd1 hn
  change 0<Z.re at hz
  change singleDefect Z=δ at hD
  have hs : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hsq : x^2=1-δ := Real.sq_sqrt (by linarith)
  have hδ : 0 < δ := hd.trans_le hdδ
  let hh := 1-Complex.normSq Z
  have hhD : hh ≤ δ := by
    rw [singleDefect_eq] at hD
    dsimp only [hh]
    nlinarith
  have hXR : 2*Z.re^2=2-δ-hh := by
    unfold singleDefect at hD
    rw [Complex.mul_re] at hD
    unfold hh
    rw [Complex.normSq_apply]
    nlinarith
  obtain ⟨hP,hQ⟩ := single_inverse_moments Z hz
  have hQ' : 2*Z.re^3*avgReal (fun t => inverseAngular Z t ^ 2)=2-hh := by
    dsimp only [hh]
    linarith
  have hxP : 0 < 2*x^3 := by positivity
  have hM : 2*x^3*((2-δ)/(2*x^3)) = 1+x^2 := by
    rw [mul_comm,div_mul_cancel₀ _ hxP.ne',hsq]
    ring
  exact single_budget hδ.le (le_refl δ) hhD hz hs hXR hsq hP hQ' hM

end
end PPT.Concrete


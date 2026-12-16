import PPT.Concrete.HeadScalar
import PPT.Concrete.SignedGeometry
import PPT.Finite.HeadEigen
import PPT.AngularMode

/-!
# Single-frequency damping in the finite-dimensional leading estimate

The ratio of the two centered mode energies is exact. Uniform control of the
Cayley damping parameter follows by comparing the two endpoints of a concave
quadratic after clearing the denominator.
-/

namespace PPT.Concrete
open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Singular PPT.Analytic TestMean
open scoped ComplexConjugate

noncomputable section

theorem real_magnitude (x : ℝ) : magnitude x = |x| := by
  unfold magnitude
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (le_of_not_gt h)).symm

theorem scalar_band_ratio {Θ : Type} {E : Average Θ ℂ}
    (A : Angles E) {e : Bool} {z : ℂ} (hz : Angles.Side complexCoordinates e z) :
    let v := Complex.normSq (cayley (eps e*z))
    (1-v)^2 * (mass E (A.centered z)).re =
      4*(1+v)*(mass E (fun t => A.rot z t-eps e)).re := by
  let v := Complex.normSq (cayley (eps e*z))
  let m := magnitude z.re
  let T := 1 + Complex.normSq z + 2*m
  let U := 1 + Complex.normSq z - 2*m
  change (1-v)^2 * (mass E (A.centered z)).re =
      4*(1+v)*(mass E (fun t => A.rot z t-eps e)).re
  have he : e = positiveSide z.re := by
    cases e
    · simpa [Angles.Side,complexCoordinates,positiveSide] using hz.le
    · simpa [Angles.Side,complexCoordinates,positiveSide] using hz
  have hm : 0 < m := by
    unfold m
    rw [real_magnitude]
    apply abs_pos.mpr
    cases e
    · simpa [Angles.Side,complexCoordinates] using hz.ne
    · simpa [Angles.Side,complexCoordinates] using hz.ne'
  have hq : v=U/T := by
    unfold v U T m
    rw [he,(signed_cayley_coords z).1]
    simp only [Geometry.qnorm,Geometry.numerator, Geometry.denominator,Complex.normSq_apply]
    rw [real_magnitude,← pow_two |z.re|,sq_abs]
    ring
  have hT : 0<T := by
    unfold T
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg _)) (by positivity)
  have he1 : 0 < 1-v := by
    have hh : (1-v)*T=4*m := by rw [hq]; field_simp; unfold U T; ring
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hT.le]
  have hread (x : ℂ) : complexCoordinates.re x = x.re := rfl
  have hsq (x : ℂ) : (PPT.Trace.sq x).re = Complex.normSq x := by
    rw [square_complex,Complex.ofReal_re]
  have hm1 := head_first_ratio A complexCoordinates realArch hz
  simp only [hread, hsq] at hm1
  change (1-v)*(mass E ((headFirst A complexCoordinates realArch hz).rem 0)).re=4*v at hm1
  have hx : mass E ((headFirst A complexCoordinates realArch hz).rem 0) =
      mass E (fun t => A.rot z t-eps e) := by
    have hh := mass_unit (E := E) (A.u e) ((headFirst A complexCoordinates realArch hz).rem 0) (A.unit_u e)
    rw [show (fun t => A.u e t*(headFirst A complexCoordinates realArch hz).rem 0 t) =
       (fun t => A.rot z t-eps e) from funext (head_first_point A complexCoordinates realArch hz)] at hh
    exact hh.symm
  rw [hx] at hm1
  have hY := A.real_fourth complexCoordinates realArch hz
  simp only [hread,hsq] at hY
  change 2*m^3 * (mass E (fun t => A.res z t*A.res z t)).re = 1+Complex.normSq z at hY
  have hscale : (mass E (A.centered z)).re =
      Complex.normSq (z*z-1)*(mass E (fun t => A.res z t*A.res z t)).re := by
    have hh := mass_factor (E := E) complexCoordinates.toReadout (z*z-1)
      (fun t => A.res z t*A.res z t)
    rw [show A.centered z = (fun t => (z*z-1)*(A.res z t*A.res z t)) from
      funext (A.centered_mode complexCoordinates hz)]
    simpa only [hread,hsq] using hh
  have hfactor : Complex.normSq (z*z-1)=v*T^2 := by
    have hε := eps_square e
    have hw : z*z-1 = (eps e*z-1)*(eps e*z+1) := by calc
      _ = eps e*eps e*(z*z)-1 := by rw [hε,one_mul]
      _ = _ := by ring
    rw [hw,Complex.normSq_mul]
    have hnr : (eps e*z).re=m := oriented_magnitude e he
    have hni : (eps e*z).im^2=z.im^2 := by cases e <;> simp [eps,signK]
    have hg : Complex.normSq z = m^2+z.im^2 := by
      rw [Complex.normSq_apply]
      unfold m
      rw [real_magnitude,sq_abs]
      ring
    have ha : Complex.normSq (eps e*z-1)=U := by
      unfold U
      rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
        sub_zero,← pow_two,← pow_two,hnr,hni,hg]
      ring
    have hb : Complex.normSq (eps e*z+1)=T := by
      unfold T
      rw [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
        add_zero,← pow_two,← pow_two,hnr,hni,hg]
      ring
    rw [ha,hb,hq]
    field_simp
  have h1 : (1-v)*T=4*m := by rw [hq]; field_simp; unfold U T; ring
  have h2 : (1+v)*T=2*(1+Complex.normSq z) := by
    rw [hq]; field_simp; unfold U T; ring
  rw [hscale,hfactor]
  have h3 : 1-v≠0 := he1.ne'
  have h4 : 1+Complex.normSq z ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)).ne'
  rw [show (mass E (fun t=>A.rot z t-eps e)).re=4*v/(1-v) from
    (eq_div_iff h3).mpr (by linarith only [hm1])]
  rw [show (mass E (fun t=>A.res z t*A.res z t)).re=(1+Complex.normSq z)/(2*m^3) from
    (eq_div_iff (show 2*m^3 ≠ 0 by positivity)).mpr (by linarith only [hY])]
  have h5 : 1-v=4*m/T := (eq_div_iff hT.ne').mpr h1
  have h6 : 1+v=2*(1+Complex.normSq z)/T := (eq_div_iff hT.ne').mpr h2
  rw [h5,h6]
  field_simp
  ring

def phaseAmplitude (l h : ℝ) := Real.sqrt (1-(l+h)/2)/(2-h)
def phaseFilter (r : ℝ) := (1-2*r)/(1+2*r)

theorem phaseFilter_anti {r s : ℝ} (hr : 0≤r) (hrs : r≤s) : phaseFilter s ≤ phaseFilter r := by
  have hs := hr.trans hrs
  unfold phaseFilter
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hrs]

theorem skew_anti {r s : ℝ} (hr : 0≤r) (hrs : r≤s) : skew s ≤ skew r := by
  have he (x : ℝ) : skew x = phaseFilter (x/2) := by
    unfold skew phaseFilter; ring_nf
  rw [he,he]
  exact phaseFilter_anti (by positivity) (by linarith)

theorem phaseAmplitude_bound {l h : ℝ} (hl : l<1) (hh : 0≤h) (hle : h≤l) :
    min (phaseAmplitude l 0) (phaseAmplitude l l) ≤ phaseAmplitude l h := by
  have hp (t : ℝ) (ht : t≤l) : 0<2-t := by linarith
  have hq (t : ℝ) (ht : t≤l) : 0≤1-(l+t)/2 := by linarith
  let c := min (phaseAmplitude l 0) (phaseAmplitude l l)
  have hc : 0≤c := le_min (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      (div_nonneg (Real.sqrt_nonneg _) (hp l le_rfl).le)
  suffices hhC : 2*c^2*(2-h)^2 ≤ 2-l-h by
    change c≤Real.sqrt (1-(l+h)/2)/(2-h)
    rw [le_div_iff₀ (hp h hle)]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (hq h hle),mul_pow]
    linarith
  have hb (t : ℝ) (ht : t≤l) (ht' : c≤phaseAmplitude l t) : 2*c^2*(2-t)^2 ≤ 2-l-t := by
    unfold phaseAmplitude at ht'
    rw [le_div_iff₀ (hp t ht)] at ht'
    have hsq := pow_le_pow_left₀ (mul_nonneg hc (hp t ht).le) ht' 2
    rw [Real.sq_sqrt (hq t ht),mul_pow] at hsq
    linarith
  have hx := hb 0 (hh.trans hle) (min_le_left _ _)
  have hy := hb l le_rfl (min_le_right _ _)
  rcases eq_or_lt_of_le (hh.trans hle) with hzero | spos
  · have hz : h=0 := by linarith
    rw [hz]
    exact hx
  · have hpol :
        l*((2-l-h)-2*c^2*(2-h)^2) =
          (l-h)*((2-l)-2*c^2*2^2)+h*((2-l-l)-2*c^2*(2-l)^2)+
          2*c^2*l*h*(l-h) := by ring
    have H₁ : 0 ≤ (2-l)-2*c^2*2^2 := by linarith
    have H₂ := sub_nonneg.mpr hy
    have H₃ : 0 ≤ 2*c^2*l*h*(l-h) := by exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
    have H₄ := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hle) H₁) (mul_nonneg hh H₂)) H₃
    rw [← hpol] at H₄
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H₄ spos)

theorem phaseFilter_zero {l : ℝ} :
    phaseFilter (phaseAmplitude l 0)=skew (Real.sqrt ((1+(1-l))/2)) := by
  unfold phaseAmplitude phaseFilter skew
  congr 2 <;> ring_nf

theorem phaseFilter_diag {l : ℝ} (hl : l<1) :
    phaseFilter (phaseAmplitude l l)=(skew (Real.sqrt (1-l)))^2 := by
  have h : Real.sqrt (1-l)^2 = 1-l := Real.sq_sqrt (by linarith)
  have h0 := Real.sqrt_nonneg (1-l)
  have h1 : 0<2-l := by linarith
  unfold phaseAmplitude phaseFilter skew
  rw [show 1-(l+l)/2=1-l by ring]
  field_simp [h1.ne',show 1+Real.sqrt (1-l)≠0 by positivity,
    show 2-l+2*Real.sqrt (1-l)≠0 by linarith]
  linear_combination -4 * (Real.sqrt (1-l)) * h

theorem phaseFilter_uniform {l h δ : ℝ} (hh : 0≤h) (hle : h≤l) (hlδ : l≤δ) (hδ : δ<1) :
    phaseFilter (phaseAmplitude l h) ≤ harmonic (1-δ) := by
  have hl := hlδ.trans_lt hδ
  have ha := phaseAmplitude_bound hl hh hle
  have hmin : 0≤min (phaseAmplitude l 0) (phaseAmplitude l l) := by
    unfold phaseAmplitude
    exact le_min (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      (div_nonneg (Real.sqrt_nonneg _) (by linarith))
  have hs := phaseFilter_anti hmin ha
  have hm := Real.sqrt_le_sqrt (show 1-δ≤1-l by linarith)
  have hj := Real.sqrt_le_sqrt (show (1+(1-δ))/2≤(1+(1-l))/2 by linarith)
  rw [harmonic]
  change _ ≤ larger ((skew (Real.sqrt (1-δ)))^2) (skew (Real.sqrt ((1+(1-δ))/2)))
  have hb (x y : ℝ) : max x y = larger x y := by unfold larger; split <;> (first | exact max_eq_left (by linarith) | exact max_eq_right (by linarith))
  rw [← hb]
  rcases le_total (phaseAmplitude l 0) (phaseAmplitude l l) with q|q
  · rw [min_eq_left q,phaseFilter_zero] at hs
    exact hs.trans ((skew_anti (Real.sqrt_nonneg _) hj).trans (le_max_right _ _))
  · rw [min_eq_right q,phaseFilter_diag hl] at hs
    have hr : Real.sqrt (1-l) ≤ 1 := by have hx : Real.sqrt (1-l) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [hh.trans hle]); simpa only [Real.sqrt_one] using hx
    have hn : 0≤skew (Real.sqrt (1-l)) := by
      unfold skew
      exact div_nonneg (sub_nonneg.mpr hr) (by positivity)
    exact hs.trans ((pow_le_pow_left₀ hn (skew_anti (Real.sqrt_nonneg _) hm) 2).trans (le_max_left _ _))

theorem harmonic_unit {δ : ℝ} (h0 : 0≤δ) (_h1 : δ<1) :
    harmonic (1-δ) ≤ 1 := by
  have hs (x : ℝ) (hx : 0≤x) : skew x≤1 := by
    unfold skew
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ht (x : ℝ) (hx : 0≤x) (hx' : x≤1) : 0≤skew x := by
    unfold skew
    exact div_nonneg (sub_nonneg.mpr hx') (by positivity)
  have h : Real.sqrt (1-δ) ≤ 1 := by have hx : Real.sqrt (1-δ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith); simpa only [Real.sqrt_one] using hx
  unfold harmonic
  change larger ((skew (Real.sqrt (1-δ)))^2) (skew (Real.sqrt ((1+(1-δ))/2))) ≤ 1
  unfold larger
  have ha := pow_le_pow_left₀ (ht _ (Real.sqrt_nonneg _) h) (hs _ (Real.sqrt_nonneg _)) 2
  have hb := hs ((Real.sqrt ((1+(1-δ))/2))) (Real.sqrt_nonneg _)
  split <;> linarith

theorem phase_scalar {z : ℂ} {e : Bool} (he : e=positiveSide z.re) {δ : ℝ}
    (hu : Complex.normSq z≤1) (hl : 1-(magnitude z.re)^2+z.im^2≤δ) (hδ : δ<1) :
    Complex.normSq (cayley (eps e*z)) ≤ harmonic (1-δ) := by
  let l := 1-(magnitude z.re)^2+z.im^2
  let h := 1-Complex.normSq z
  have h0 : 0≤h := by unfold h; linarith
  have hr : l-h=2*z.im^2 := by
    unfold l h
    rw [real_magnitude,sq_abs,Complex.normSq_apply]; ring
  have hle : h≤l := by linarith [sq_nonneg z.im]
  have hs : Real.sqrt (1-(l+h)/2)=magnitude z.re := by
    have heq : 1-(l+h)/2=(magnitude z.re)^2 := by
      unfold l h
      rw [real_magnitude,sq_abs,Complex.normSq_apply]; ring
    rw [heq,Real.sqrt_sq (by rw [real_magnitude]; exact abs_nonneg _)]
  have heq : Complex.normSq (cayley (eps e*z)) = phaseFilter (phaseAmplitude l h) := by
    rw [he,(signed_cayley_coords z).1]
    unfold phaseFilter phaseAmplitude Geometry.qnorm Geometry.numerator Geometry.denominator
    rw [hs]
    have hn : 1+magnitude z.re*magnitude z.re+z.im^2=2-h := by
      unfold h
      rw [real_magnitude,← pow_two |z.re|,sq_abs,Complex.normSq_apply]
      ring
    rw [hn]
    have hpos : 0<2-h := by linarith [hle,hl,hδ]
    have hm : 0≤magnitude z.re := by rw [real_magnitude]; exact abs_nonneg _
    field_simp [hpos.ne',show 2-h+2*magnitude z.re≠0 by linarith]
  rw [heq]
  exact phaseFilter_uniform h0 hle hl hδ

end
end PPT.Concrete

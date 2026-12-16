
import PPT.Concrete.MixedWeighted
import PPT.Concrete.RealTiltWide

/-! The exact mixed angular moment (10) and the large-dimension exclusion. -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia
noncomputable section
set_option maxHeartbeats 1800000

variable {n : ℕ}

namespace NormalizedPencil

theorem leading_tilt_magnitude (P : NormalizedPencil n) :
    imTrace complexCoordinates (P.Y 0) (1/(n:ℝ))=|P.meanLeading.im| := by
  unfold imTrace meanLeading
  rw [tr_fin,Complex.div_natCast_im]
  change 1/(n:ℝ)*magnitude ((P.Y 0).trace.im)=_
  unfold magnitude
  rw [abs_div,abs_of_nonneg (by positivity : 0≤(n:ℝ))]
  by_cases h : (P.Y 0).trace.im<0
  · rw [ite_eq_left h,abs_of_neg h]; ring
  · rw [ite_eq_right h,abs_of_nonneg (not_lt.mp h)]; ring

theorem leading_trace_magnitude (P : NormalizedPencil n) :
    traceMagnitude complexCoordinates (P.Y 0)=‖P.meanLeading‖ := by
  unfold traceMagnitude meanLeading
  rw [tr_fin]
  change Real.sqrt ((1/(n:ℝ))^2*(PPT.Trace.sq (P.Y 0).trace).re)=_
  rw [square_complex,Complex.ofReal_re,← Complex.sq_norm,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity),Real.sqrt_sq (norm_nonneg _),Complex.norm_div,Complex.norm_natCast]
  ring

theorem leading_tilt_radius_wide (P : NormalizedPencil n) (hd : 6 ≤ n) :
    |P.meanLeading.im| ≤ 3/10 := by
  let H := P.balanced hd
  let r := imTrace complexCoordinates (P.Y 0) (1/(n:ℝ))
  have hr : r=|P.meanLeading.im| := by
    unfold r imTrace meanLeading
    rw [tr_fin,Complex.div_natCast_im]
    change 1/(n:ℝ)*magnitude ((P.Y 0).trace.im)=_
    unfold magnitude
    rw [abs_div,abs_of_nonneg (by positivity : 0≤(n:ℝ))]
    by_cases h : (P.Y 0).trace.im<0
    · rw [ite_eq_left h,abs_of_neg h]; ring
    · rw [ite_eq_right h,abs_of_nonneg (not_lt.mp h)]; ring
  have h := leading_scalars H.coord H.eigenvalue H.amp H.Y H.ppt H.disk
    (by omega : 6≤n) H.largest H.normalized H.phase H.orientation
  have hbound : 2*r^2 ≤ (1-H.α)*(1/(n:ℝ)) := h.2.2.2.2.2.2.2.2
  have hdR : (6:ℝ)≤(n:ℝ) := by exact_mod_cast hd
  have hnR : 0<(n:ℝ) := by linarith
  have h1 : (1/(n:ℝ))≤1/6 := by apply (div_le_div_iff₀ hnR (by norm_num)).mpr; linarith
  have hα : 0<H.α := P.alpha_pos _
  have hsmall : 2*r^2≤1/6 := hbound.trans ((mul_le_mul_of_nonneg_right
    (show 1-H.α≤1 by linarith) (one_div_nonneg.mpr hnR.le)).trans (by simpa using h1))
  rw [← hr]
  apply (sq_le_sq₀ (by rw [hr]; exact abs_nonneg _) (by norm_num : (0:ℝ)≤3/10)).mp
  nlinarith


theorem tiltMain_average (P : NormalizedPencil n) (hd : 6 ≤ n) :
    let a := (P.balanced hd).α
    let r := |P.meanLeading.im|
    avgReal (fun t => (1+circleTilt (P.Y 0) t)*Real.exp (2*circleTilt (P.Y 0) t)*
      P.inverseCircleTilt t) ≤ Real.sqrt ((rootMoment a)^2*(1+11*r^2)) := by
  let z := circleTilt (P.Y 0)
  let a := (P.balanced hd).α
  let r := |P.meanLeading.im|
  let F := fun t => (1+z t)*Real.exp (2*z t)
  let S := P.inverseCircleTilt
  let M := rootMoment a
  let f₀ := 1+11*r^2
  have hc : Continuous z := by unfold z circleTilt; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have hS : Continuous S := P.inverseCircleTilt_continuous (by omega)
  have h₁ := avgReal_cauchy hF hS
  have hn : 0≤M := (rootMoment_spec (P.alpha_pos (by omega))).1
  have hm : circleRms S ≤ M := by
    apply (sq_le_sq₀ (circleRms_nn _) hn).mp
    rw [circleRms_sq]
    exact (P.inverseCircleTilt_moments (by omega)).2
  have hf : circleRms F ≤ Real.sqrt f₀ := by
    apply Real.sqrt_le_sqrt
    have hh (t : ℝ) : F t^2=(1+z t)^2*Real.exp (4*z t) := by
      unfold F
      rw [mul_pow,← Real.exp_nat_mul]
      congr 2
      ring
    rw [funext hh]
    have hb := avgReal_expTilt_bound_wide P.meanLeading.im (P.leading_tilt_radius_wide hd)
    simpa only [z,r,f₀,circleTilt,angleTilt,meanLeading,sq_abs] using hb
  calc
    _ ≤ circleRms F*circleRms S := h₁
    _ ≤ Real.sqrt f₀*M := mul_le_mul hf hm (circleRms_nn _) (Real.sqrt_nonneg _)
    _ = _ := by
      change _ = Real.sqrt (M^2*f₀)
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn,mul_comm]

theorem mixed_resolvent_continuous (P : NormalizedPencil n) (hd : 6 ≤ n) (Y : CMat n) :
    Continuous (fun t => Complex.normSq
      (resolventTracePair (P.resolventNative hd t) (turningMatrix (P.Y 0) t) Y)) := by
  apply Complex.continuous_normSq.comp
  unfold resolventTracePair
  have hc := P.resolvent_continuous hd
  have hl : Continuous (fun t => turningMatrix (P.Y 0) t) := by unfold turningMatrix; fun_prop
  exact ((hc.mul hl).mul (hc.mul continuous_const)).matrix_trace

theorem averaged_mixed_pair (P : NormalizedPencil n) (hd : 6 ≤ n) (i : Fin (P.m+1)) :
    let a := (P.balanced hd).α
    let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
    let w := 1/((n:ℝ)-2)
    let r := |P.meanLeading.im|
    let A := Real.sqrt (1/Real.sqrt a)
    let M := rootMoment a
    let p := Real.sqrt (M^2*(1+11*r^2))
    let l := 2*‖P.meanLeading‖*A+(11/10:ℝ)*δ*M
    w^2*avgReal (fun t => Complex.normSq (resolventTracePair
      (P.resolventNative hd t) (turningMatrix (P.Y 0) t) (P.Y i))) ≤
      ((n:ℝ)/((n:ℝ)-2))^n*(p+w*(1+14/5*r)*l^2)-1 := by
  let a := (P.balanced hd).α
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  let w := 1/((n:ℝ)-2)
  let r := |P.meanLeading.im|
  let A := Real.sqrt (1/Real.sqrt a)
  let M := rootMoment a
  let p := Real.sqrt (M^2*(1+11*r^2))
  let l := 2*‖P.meanLeading‖*A+(11/10:ℝ)*δ*M
  let z := circleTilt (P.Y 0)
  let S := P.inverseCircleTilt
  let R := P.resolventNative hd
  let L := turningMatrix (P.Y 0)
  let g := fun t => Complex.normSq (resolventTracePair (R t) (L t) (P.Y i))
  let e := fun t => Complex.normSq (curveLinear P.Y t (R t))
  let u := fun t => (1+z t)*Real.exp (2*z t)*S t
  let v := fun t => e t*S t
  let b := ((n:ℝ)/((n:ℝ)-2))^n
  let c := w*(1+14/5*r)
  have hr : r≤3/10 := P.leading_tilt_radius_wide hd
  have hrr : 0≤r := abs_nonneg _
  have hn' : 2<n := by omega
  have hnR : (2:ℝ)<(n:ℝ) := by exact_mod_cast hn'
  have hw : 0<w := one_div_pos.mpr (sub_pos.mpr hnR)
  have hb : 0≤b := pow_nonneg (div_nonneg (by positivity) (sub_pos.mpr hnR).le) _
  have hc : 0≤c := mul_nonneg hw.le (by linarith)
  have havZ : avgReal z=0 := avgReal_angleTilt P.meanLeading.im
  have hpoint (t : ℝ) : w^2*g t ≤ b*(u t+c*v t)-(1+z t) := by
    have hz : |z t|≤r := angleTilt_abs_le P.meanLeading.im t
    have hpos : 0<1+z t := by linarith only [neg_abs_le (z t),hz,hr]
    have hM := circle_det_nonzero (P.Y 0) P.z P.leading_charpoly (P.eigen_re_ne_zero hd) t
    have hR : circleMatrix (P.Y 0) t*R t=1 := P.resolvent_right_inverse hd t
    have h := pointwise_mixed P.Y P.disk hn' t (R t) hR hM hpos i
    change w^2*g t ≤ (b*Real.exp (2*z t)*S t-1)*(1+z t+w*e t) at h
    apply h.trans
    have he : Real.exp (2*z t)≤1+14/5*r := by
      apply le_trans (Real.exp_le_exp.mpr ?_) (mixed_exp_bound r hrr (by linarith))
      linarith only [le_abs_self (z t),hz]
    have he' := mul_le_mul_of_nonneg_left he
      (show 0≤b*w*e t*S t from mul_nonneg (mul_nonneg (mul_nonneg hb hw.le)
        (Complex.normSq_nonneg _)) (P.inverseCircleTilt_pos hd t).le)
    have hEn : 0≤w*e t := mul_nonneg hw.le (Complex.normSq_nonneg _)
    unfold c u v
    linarith only [he',hEn]
  have hz : Continuous z := by unfold z circleTilt; fun_prop
  have hS : Continuous S := P.inverseCircleTilt_continuous hd
  have hg : Continuous g := P.mixed_resolvent_continuous hd _
  have he : Continuous e := Complex.continuous_normSq.comp (P.curveLinear_continuous hd)
  have hu : Continuous u := by unfold u; fun_prop
  have hv : Continuous v := he.mul hS
  have hh : Continuous (fun t => b*(u t+c*v t)-(1+z t)) :=
    (continuous_const.mul (hu.add (continuous_const.mul hv))).sub (continuous_const.add hz)
  have H : avgReal (fun t => w^2*g t) ≤ avgReal (fun t => b*(u t+c*v t)-(1+z t)) :=
    avgReal_mono (f:=fun t => w^2*g t) (g:=fun t => b*(u t+c*v t)-(1+z t))
      (continuous_const.mul hg) hh hpoint
  have hfun (t : ℝ) : b*(u t+c*v t)-(1+z t)=b*u t+(b*c)*v t+(-1)+(-1)*z t := by ring
  have hEq : avgReal (fun t => b*(u t+c*v t)-(1+z t)) =
      b*avgReal u+(b*c)*avgReal v-1 := by
    rw [funext hfun,avgReal_add (f:=fun t => b*u t+(b*c)*v t+(-1)) (g:=fun t => (-1)*z t)
      (((continuous_const.mul hu).add (continuous_const.mul hv)).add continuous_const)
      (continuous_const.mul hz),
      avgReal_add (f:=fun t => b*u t+(b*c)*v t) (g:=fun _ => (-1:ℝ))
        ((continuous_const.mul hu).add (continuous_const.mul hv)) continuous_const,
      avgReal_add (f:=fun t => b*u t) (g:=fun t => (b*c)*v t)
        (continuous_const.mul hu) (continuous_const.mul hv),
      avgReal_scale,avgReal_scale,avgReal_scale,havZ]
    rw [show (fun _ : ℝ => (-1:ℝ))=(fun _ => (-1:ℝ)*1) from by simp,avgReal_scale,avgReal_one]
    ring
  rw [hEq,avgReal_scale (w^2) g] at H
  have huB : avgReal u≤p := P.tiltMain_average hd
  have hvB : avgReal v≤l^2 := P.curveLinear_weighted_bound hd
  have hbnd := add_le_add (mul_le_mul_of_nonneg_left huB hb)
    (mul_le_mul_of_nonneg_left hvB (mul_nonneg hb hc))
  have hfinal : w^2*avgReal g≤b*(p+c*l^2)-1 := by
    calc
      _ ≤ b*avgReal u+(b*c)*avgReal v-1 := H
      _ ≤ b*p+(b*c)*l^2-1 := sub_le_sub_right hbnd 1
      _ = _ := by ring
  dsimp only [g,b,p,c,l,A,a,M,w,r,δ,R,L] at hfinal
  dsimp only
  exact hfinal

theorem mixed_pair_eq (P : NormalizedPencil n) (hd : 6 ≤ n) (i : Fin (P.m+1)) :
    let H := P.balanced hd
    H.mixedPair (H.turn ordinaryAngles.c ordinaryAngles.q) i =
      (1/(n:ℝ))^2*avgReal (fun t => Complex.normSq (resolventTracePair
        (P.resolventNative hd t) (turningMatrix (P.Y 0) t) (P.Y i))) := by
  let H := P.balanced hd
  let R := P.resolventNative hd
  let L := turningMatrix (P.Y 0)
  let g := fun t => Complex.normSq (resolventTracePair (R t) (L t) (P.Y i))
  have hg := P.mixed_resolvent_continuous hd (P.Y i)
  have he (t : ℝ) : coupling (P.turnNative hd t) (H.unweighted t i) = (g t:ℂ) := by
    rw [P.turn_eq]
    change coupling (L t*R t) (PPT.Trace.mul (PPT.Frame.fin n) (P.Y i) (R t))=_
    unfold coupling traceMass g resolventTracePair
    rw [mul_fin,mul_fin,tr_fin,square_complex]
    congr 2
    have ht₁ : (L t*R t*(P.Y i*R t)).trace=((L t*R t*P.Y i)*R t).trace := by
      simp only [Matrix.mul_assoc]
    have ht₂ : (R t*(L t*R t*P.Y i)).trace=(R t*L t*(R t*P.Y i)).trace := by
      simp only [Matrix.mul_assoc]
    rw [ht₁,Matrix.trace_mul_comm (L t*R t*P.Y i) (R t),ht₂]
  change (1/(n:ℝ))^2*(ordinaryAverage.eval (fun t => coupling (P.turnNative hd t)
      (H.unweighted t i))).re=(1/(n:ℝ))^2*avgReal g
  rw [funext he,ordinary_average_real (f:=g) hg,Complex.ofReal_re]

theorem normalized_rawMixed (P : NormalizedPencil n) (hd : 32 ≤ n) :
    let H := P.balanced (show 6≤n by omega)
    H.RawMixed (H.turn ordinaryAngles.c ordinaryAngles.q) := by
  let hn : 6≤n := by omega
  let H := P.balanced hn
  let a := H.α
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  let x := 1/(n:ℝ)
  let w := 1/((n:ℝ)-2)
  let τ := (n:ℝ)/((n:ℝ)-2)
  let r := |P.meanLeading.im|
  let A := Real.sqrt (1/Real.sqrt a)
  let M := rootMoment a
  let p := Real.sqrt (M^2*(1+11*r^2))
  let μ := ‖P.meanLeading‖
  let l := 2*μ*A+(11/10:ℝ)*δ*M
  let s := p+w*(1+14/5*r)*l^2
  let C := (1+2*w)^(n-2)*s-(1-2*x)^2
  have hnR : (2:ℝ)<(n:ℝ) := by exact_mod_cast (show 2<n by omega)
  have hN : (n:ℝ)≠0 := by linarith
  have hD : ((n:ℝ)-2)≠0 := by linarith
  have hw : 0<w := one_div_pos.mpr (sub_pos.mpr hnR)
  have hx : w*(1-2*x)=x := by dsimp only [w,x]; field_simp [hN,hD]
  have hτ : τ = 1+2*w := by dsimp only [τ,w]; field_simp [hD]; ring
  have hτ' : (1-2*x)*τ=1 := by dsimp only [x,τ]; field_simp [hN,hD]
  have hpow : (1-2*x)^2*τ^n=(1+2*w)^(n-2) := by
    have hp : τ^n=τ^(n-2)*τ^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [hp,show (1-2*x)^2*(τ^(n-2)*τ^2) = ((1-2*x)*τ)^2*τ^(n-2) by ring,hτ',one_pow,one_mul,hτ]
  apply H.rawMixed_of_each (H.turn ordinaryAngles.c ordinaryAngles.q) C
  · intro i hi
    have hh := P.averaged_mixed_pair hn i
    let g := fun t => Complex.normSq (resolventTracePair
      (P.resolventNative hn t) (turningMatrix (P.Y 0) t) (P.Y i))
    change w^2*avgReal g≤τ^n*s-1 at hh
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (1-2*x))
    have hL : (1-2*x)^2*(w^2*avgReal g)=x^2*avgReal g := by
      linear_combination avgReal g*(congrArg (fun y : ℝ => y^2) hx)
    have hR : (1-2*x)^2*(τ^n*s-1)=C := by
      unfold C
      linear_combination s*hpow
    rw [hL,hR] at hm
    rw [P.mixed_pair_eq hn i]
    exact hm
  · change PPT.Analytic.Mixed x a (Real.sqrt a) M
      (traceMagnitude complexCoordinates (P.Y 0))
      (imTrace complexCoordinates (P.Y 0) x) C
    rw [P.leading_trace_magnitude,P.leading_tilt_magnitude]
    refine ⟨n-2,w,A,p,hw.le,?_,hx,Real.sqrt_nonneg _,?_,Real.sqrt_nonneg _,?_,?_⟩
    · change ((n-2:ℕ):ℝ)*w=1
      rw [Nat.cast_sub (by omega : 2≤n)]
      change ((n:ℝ)-2)*(1/((n:ℝ)-2))=1
      rw [one_div,mul_inv_cancel₀ hD]
    · have hp : 0<Real.sqrt a := Real.sqrt_pos.mpr (P.alpha_pos hn)
      change (Real.sqrt (1/Real.sqrt a))^2*Real.sqrt a=1
      rw [Real.sq_sqrt (one_div_nonneg.mpr hp.le),one_div,inv_mul_cancel₀ hp.ne']
    · exact Real.sq_sqrt (by positivity)
    · apply le_of_eq
      have hδ : δ=1-a := by change δ=1-(1-δ); ring
      unfold C s l
      rw [hδ]
      ring

theorem large_impossible (P : NormalizedPencil n) (hd : 32 ≤ n) : False := by
  let hn : 6≤n := by omega
  exact (P.balanced hn).large_angular_exclusion ordinaryAngles realArch
    (fun _ _ => rfl) hd (P.normalized_tail hn) (P.normalized_rawMixed hd)

end NormalizedPencil
end
end PPT.Concrete


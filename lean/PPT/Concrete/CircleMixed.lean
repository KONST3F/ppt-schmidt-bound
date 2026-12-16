
import PPT.Concrete.CircleContext
import PPT.Concrete.RealCircleL2

/-! The mixed inverse-weight linear error in ordinary angular L². -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia
open PPT.Analytic.DefectConcentration
noncomputable section
set_option maxHeartbeats 1800000

variable {n : ℕ}

private def positiveContextRe (z : ℂ) : ℂ := ⟨|z.re|,z.im⟩

private theorem positiveContextRe_norm (z : ℂ) : Complex.normSq (positiveContextRe z)=Complex.normSq z := by
  simp only [Complex.normSq_apply,positiveContextRe,← pow_two,sq_abs]

private theorem positiveContextRe_defect (z : ℂ) : singleDefect (positiveContextRe z)=singleDefect z := by
  rw [singleDefect_eq,singleDefect_eq,positiveContextRe_norm]
  rfl

private theorem positiveContextRe_inv (z : ℂ) : inverseAngular (positiveContextRe z)=inverseAngular z := by
  funext t
  unfold inverseAngular
  rw [angularDenNorm _ _ _ (Real.cos_sq_add_sin_sq _),
    angularDenNorm _ _ _ (Real.cos_sq_add_sin_sq _),positiveContextRe_norm]
  rfl

namespace CircleContext

variable {P : NormalizedPencil n}

theorem single_inverse_fourth (T : CircleContext P) (i : Fin n) :
    avgReal (fun t => inverseAngular (P.z i) t^2) ≤ (rootMoment T.alpha)^2 := by
  let z := P.z i
  let Z := positiveContextRe z
  let δ₁ := singleDefect z
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  let α := T.alpha
  let s := Real.sqrt α
  let h := 1-Complex.normSq Z
  let U := avgReal (inverseAngular Z)
  let V := avgReal (fun t => inverseAngular Z t^2)
  let M := (rootMoment α)^2
  have hr : 0<Z.re := abs_pos.mpr (T.nonzero_re i)
  have hS : s^2=1-δ := Real.sq_sqrt (T.alpha_pos).le
  have hss : s^2=α := Real.sq_sqrt (T.alpha_pos).le
  have hs : 0<s := Real.sqrt_pos.mpr (T.alpha_pos)
  have hhh : h≤δ₁ := by
    change 1-Complex.normSq Z≤singleDefect z
    rw [positiveContextRe_norm,singleDefect_eq]
    nlinarith [sq_nonneg z.im]
  have hX : 2*Z.re^2=2-δ₁-h := by
    rw [show δ₁=singleDefect Z from (positiveContextRe_defect z).symm]
    unfold h
    rw [singleDefect,Complex.normSq_apply,Complex.mul_re]
    ring
  obtain ⟨hU,hV⟩ := single_inverse_moments Z hr
  have hV' : 2*Z.re^3*V=2-h := by
    dsimp only [V,h]
    linarith
  have hM : 2*s^3*M=1+s^2 := by
    have H := (rootMoment_spec (T.alpha_pos)).2
    change 2*α*s*M=1+α at H
    linear_combination H + (2*s*M-1)*hss
  have result := single_budget (P.defect_each_nonneg i) (P.defect_each_le i)
    hhh hr hs hX hS hU hV' hM
  simpa only [V,Z,positiveContextRe_inv] using result.2

theorem curveLinear_continuous (T : CircleContext P) :
    Continuous (fun t => curveLinear P.Y t (T.R t)) := by
  unfold curveLinear mixedDamp
  simp only [PencilCoeff.cross_base_turn]
  have hturn : Continuous (fun t => turningMatrix (P.Y 0) t) := by
    unfold turningMatrix
    fun_prop
  have hp : Continuous (fun t => (T.R t*turningMatrix (P.Y 0) t).trace) :=
    ((T.continuousR).mul hturn).matrix_trace
  exact hp.sub (by fun_prop)

def normInverse (z : ℂ) (t : ℝ) :=
  ‖scalarDen (Real.cos t) (Real.sin t) z‖⁻¹

theorem normInverse_continuous (z : ℂ) (hr : z.re≠0) : Continuous (normInverse z) := by
  unfold normInverse
  apply Continuous.inv₀
  · unfold scalarDen
    fun_prop
  · intro t
    exact norm_ne_zero_iff.mpr (scalarDen_ne (Real.cos_sq_add_sin_sq t) hr)

theorem normInverse_sq (z : ℂ) (t : ℝ) : normInverse z t ^ 2 = inverseAngular z t := by
  rw [normInverse,inv_pow,Complex.sq_norm,inverseAngular]

theorem curveLinear_weighted_bound (T : CircleContext P) :
    let α := T.alpha
    let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
    let M := rootMoment α
    let A := Real.sqrt (1/Real.sqrt α)
    avgReal (fun t => Complex.normSq (curveLinear P.Y t (T.R t))*P.inverseCircleTilt t)
      ≤ (2*‖P.meanLeading‖*A+(11/10:ℝ)*δ*M)^2 := by
  let α := T.alpha
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  let M := rootMoment α
  let A := Real.sqrt (1/Real.sqrt α)
  let S := P.inverseCircleTilt
  let J := fun t => Real.sqrt (S t)
  let ell := fun t => curveLinear P.Y t (T.R t)
  let f := fun t => J t*‖ell t‖
  let g := fun t => (2*‖P.meanLeading‖)*J t
  let w := fun i : Fin n => (11/10:ℝ)*singleDefect (P.z i)
  let b := fun i t => J t*normInverse (P.z i) t
  let v := fun i t => w i*b i t
  let Z := fun t => g t+∑ i, v i t
  have hSn : ∀ t, 0≤S t := fun t => (T.inverseCircleTilt_pos t).le
  have hSc : Continuous S := T.inverseCircleTilt_continuous
  have hJ : Continuous J := Real.continuous_sqrt.comp hSc
  have hf : Continuous f := hJ.mul ((T.curveLinear_continuous).norm)
  have hg : Continuous g := continuous_const.mul hJ
  have hi (i : Fin n) : Continuous (b i) := hJ.mul (normInverse_continuous _ (T.nonzero_re i))
  have hv (i : Fin n) : Continuous (v i) := continuous_const.mul (hi i)
  have hZ : Continuous Z := hg.add (continuous_finsetSum _ (fun i _ => hv i))
  have hdom (t : ℝ) : f t ≤ Z t := by
    have hh := mul_le_mul_of_nonneg_left (T.curveLinear_bound t) (Real.sqrt_nonneg (S t))
    unfold f Z g v b w
    change J t*‖ell t‖ ≤ 2*‖P.meanLeading‖*J t+∑ i, 11/10*singleDefect (P.z i)*
      (J t*normInverse (P.z i) t)
    have he : J t*(2*‖P.meanLeading‖+11/10*∑ i, singleDefect (P.z i)/
        ‖scalarDen (Real.cos t) (Real.sin t) (P.z i)‖) =
        2*‖P.meanLeading‖*J t+∑ i, 11/10*singleDefect (P.z i)*(J t*normInverse (P.z i) t) := by
      rw [_root_.mul_add]
      congr 1
      · ring
      · rw [← mul_assoc,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        unfold normInverse
        ring
    rw [← he]
    exact hh
  have hrms := circleRms_mono hf hZ (fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hdom
  have hJr : circleRms J≤A := by
    unfold circleRms A
    apply Real.sqrt_le_sqrt
    simp only [J,Real.sq_sqrt (hSn _)]
    exact (T.inverseCircleTilt_moments).1
  have hM : 0≤M := (rootMoment_spec (T.alpha_pos)).1
  have hbi (i : Fin n) : circleRms (b i)≤M := by
    apply (sq_le_sq₀ (circleRms_nn _) hM).mp
    rw [circleRms_sq]
    have hsq (t : ℝ) : b i t^2=S t*inverseAngular (P.z i) t := by
      unfold b
      rw [mul_pow, normInverse_sq]
      change (Real.sqrt (S t))^2*inverseAngular (P.z i) t=_
      rw [Real.sq_sqrt (hSn t)]
    rw [funext hsq]
    have h := avgReal_cauchy hSc (inverseAngular_continuous _ (T.nonzero_re i))
    have hz : circleRms S ≤ M := by
      apply (sq_le_sq₀ (circleRms_nn _) hM).mp
      rw [circleRms_sq]
      exact (T.inverseCircleTilt_moments).2
    have hi' : circleRms (inverseAngular (P.z i)) ≤ M := by
      apply (sq_le_sq₀ (circleRms_nn _) hM).mp
      rw [circleRms_sq]
      exact T.single_inverse_fourth i
    exact h.trans (by
      rw [pow_two]
      exact mul_le_mul hz hi' (circleRms_nn _) hM)
  have hgi : circleRms g ≤ 2*‖P.meanLeading‖*A := by
    rw [show circleRms g=(2*‖P.meanLeading‖)*circleRms J from
      circleRms_scale _ (by positivity) _]
    exact mul_le_mul_of_nonneg_left hJr (by positivity)
  have hvi (i : Fin n) : circleRms (v i) ≤ w i*M := by
    have hwi : 0≤w i := mul_nonneg (by norm_num) (P.defect_each_nonneg i)
    rw [show circleRms (v i)=w i*circleRms (b i) from circleRms_scale _ hwi _]
    exact mul_le_mul_of_nonneg_left (hbi i) hwi
  have hsum : (∑ i, w i*M)=(11/10:ℝ)*δ*M := by
    simp only [w,← Finset.sum_mul,← Finset.mul_sum]
    rw [← defect_list_fin,P.spectral_defect_eq]
  have hsumR := (circleRms_sum_le Finset.univ v (fun i _ => hv i)).trans
    (Finset.sum_le_sum (fun i _ => hvi i))
  rw [hsum] at hsumR
  have hr : circleRms f ≤ 2*‖P.meanLeading‖*A+(11/10:ℝ)*δ*M :=
    hrms.trans ((circleRms_triangle hg (continuous_finsetSum _ (fun i _ => hv i))).trans
      (add_le_add hgi hsumR))
  have hsq := pow_le_pow_left₀ (circleRms_nn f) hr 2
  have he (t : ℝ) : f t^2=Complex.normSq (ell t)*S t := by
    unfold f J
    rw [mul_pow,Real.sq_sqrt (hSn t),Complex.sq_norm,mul_comm]
  rw [circleRms_sq,funext he] at hsq
  exact hsq


private theorem mixed_exp_bound31 (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 31/100) :
    Real.exp (2*r) ≤ 1+14/5*r := by
  have hnum := Real.exp_bound' (x:=(31/50:ℝ)) (by norm_num) (by norm_num) (n:=10) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hnum
  have he : Real.exp (31/50) ≤ 1+14/5*(31/100:ℝ) := by linarith
  let a := (100:ℝ)/31*r
  have h0 : 0 ≤ a := by dsimp [a]; positivity
  have h1 : a ≤ 1 := by dsimp [a]; linarith
  have h := ordinaryExpLog.convex a (31/50) 0 h0 h1
  change Real.exp (a*(31/50)+(1-a)*0) ≤ a*Real.exp (31/50)+(1-a)*Real.exp 0 at h
  rw [Real.exp_zero,show a*(31/50)+(1-a)*0=2*r by dsimp [a]; ring] at h
  have H := mul_le_mul_of_nonneg_left he h0
  dsimp [a] at H h
  linarith

theorem tiltMain_average (T : CircleContext P) :
    let a := T.alpha
    let r := |P.meanLeading.im|
    avgReal (fun t => (1+circleTilt (P.Y 0) t)*Real.exp (2*circleTilt (P.Y 0) t)*
      P.inverseCircleTilt t) ≤ Real.sqrt ((rootMoment a)^2*(1+11*r^2)) := by
  let z := circleTilt (P.Y 0)
  let a := T.alpha
  let r := |P.meanLeading.im|
  let F := fun t => (1+z t)*Real.exp (2*z t)
  let S := P.inverseCircleTilt
  let M := rootMoment a
  let f₀ := 1+11*r^2
  have hc : Continuous z := by unfold z circleTilt; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have hS : Continuous S := T.inverseCircleTilt_continuous
  have h₁ := avgReal_cauchy hF hS
  have hn : 0≤M := (rootMoment_spec (T.alpha_pos)).1
  have hm : circleRms S ≤ M := by
    apply (sq_le_sq₀ (circleRms_nn _) hn).mp
    rw [circleRms_sq]
    exact (T.inverseCircleTilt_moments).2
  have hf : circleRms F ≤ Real.sqrt f₀ := by
    apply Real.sqrt_le_sqrt
    have hh (t : ℝ) : F t^2=(1+z t)^2*Real.exp (4*z t) := by
      unfold F
      rw [mul_pow,← Real.exp_nat_mul]
      congr 2
      ring
    rw [funext hh]
    have hb := avgReal_expTilt_bound_strong P.meanLeading.im (T.radius)
    simpa only [z,r,f₀,circleTilt,angleTilt,NormalizedPencil.meanLeading,sq_abs] using hb
  calc
    _ ≤ circleRms F*circleRms S := h₁
    _ ≤ Real.sqrt f₀*M := mul_le_mul hf hm (circleRms_nn _) (Real.sqrt_nonneg _)
    _ = _ := by
      change _ = Real.sqrt (M^2*f₀)
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn,mul_comm]

theorem mixed_resolvent_continuous (T : CircleContext P) (Y : CMat n) :
    Continuous (fun t => Complex.normSq
      (resolventTracePair (T.R t) (turningMatrix (P.Y 0) t) Y)) := by
  apply Complex.continuous_normSq.comp
  unfold resolventTracePair
  have hc := T.continuousR
  have hl : Continuous (fun t => turningMatrix (P.Y 0) t) := by unfold turningMatrix; fun_prop
  exact ((hc.mul hl).mul (hc.mul continuous_const)).matrix_trace

theorem averaged_mixed_pair (T : CircleContext P) (i : Fin (P.m+1)) :
    let a := T.alpha
    let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
    let w := 1/((n:ℝ)-2)
    let r := |P.meanLeading.im|
    let A := Real.sqrt (1/Real.sqrt a)
    let M := rootMoment a
    let p := Real.sqrt (M^2*(1+11*r^2))
    let l := 2*‖P.meanLeading‖*A+(11/10:ℝ)*δ*M
    w^2*avgReal (fun t => Complex.normSq (resolventTracePair
      (T.R t) (turningMatrix (P.Y 0) t) (P.Y i))) ≤
      ((n:ℝ)/((n:ℝ)-2))^n*(p+w*(1+14/5*r)*l^2)-1 := by
  let a := T.alpha
  let δ := PPT.Inertia.defect complexCoordinates (P.Y 0)
  let w := 1/((n:ℝ)-2)
  let r := |P.meanLeading.im|
  let A := Real.sqrt (1/Real.sqrt a)
  let M := rootMoment a
  let p := Real.sqrt (M^2*(1+11*r^2))
  let l := 2*‖P.meanLeading‖*A+(11/10:ℝ)*δ*M
  let z := circleTilt (P.Y 0)
  let S := P.inverseCircleTilt
  let R := T.R
  let L := turningMatrix (P.Y 0)
  let g := fun t => Complex.normSq (resolventTracePair (R t) (L t) (P.Y i))
  let e := fun t => Complex.normSq (curveLinear P.Y t (R t))
  let u := fun t => (1+z t)*Real.exp (2*z t)*S t
  let v := fun t => e t*S t
  let b := ((n:ℝ)/((n:ℝ)-2))^n
  let c := w*(1+14/5*r)
  have hr : r≤31/100 := T.radius
  have hrr : 0≤r := abs_nonneg _
  have hn' : 2<n := T.dim
  have hnR : (2:ℝ)<(n:ℝ) := by exact_mod_cast hn'
  have hw : 0<w := one_div_pos.mpr (sub_pos.mpr hnR)
  have hb : 0≤b := pow_nonneg (div_nonneg (by positivity) (sub_pos.mpr hnR).le) _
  have hc : 0≤c := mul_nonneg hw.le (by linarith)
  have havZ : avgReal z=0 := avgReal_angleTilt P.meanLeading.im
  have hpoint (t : ℝ) : w^2*g t ≤ b*(u t+c*v t)-(1+z t) := by
    have hz : |z t|≤r := angleTilt_abs_le P.meanLeading.im t
    have hpos : 0<1+z t := by linarith only [neg_abs_le (z t),hz,hr]
    have hM := circle_det_nonzero (P.Y 0) P.z P.leading_charpoly T.nonzero_re t
    have hR : circleMatrix (P.Y 0) t*R t=1 := T.right_inv t
    have h := pointwise_mixed P.Y P.disk hn' t (R t) hR hM hpos i
    change w^2*g t ≤ (b*Real.exp (2*z t)*S t-1)*(1+z t+w*e t) at h
    apply h.trans
    have he : Real.exp (2*z t)≤1+14/5*r := by
      apply le_trans (Real.exp_le_exp.mpr ?_) (mixed_exp_bound31 r hrr hr)
      linarith only [le_abs_self (z t),hz]
    have he' := mul_le_mul_of_nonneg_left he
      (show 0≤b*w*e t*S t from mul_nonneg (mul_nonneg (mul_nonneg hb hw.le)
        (Complex.normSq_nonneg _)) (T.inverseCircleTilt_pos t).le)
    have hEn : 0≤w*e t := mul_nonneg hw.le (Complex.normSq_nonneg _)
    unfold c u v
    linarith only [he',hEn]
  have hz : Continuous z := by unfold z circleTilt; fun_prop
  have hS : Continuous S := T.inverseCircleTilt_continuous
  have hg : Continuous g := T.mixed_resolvent_continuous _
  have he : Continuous e := Complex.continuous_normSq.comp (T.curveLinear_continuous)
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
  have huB : avgReal u≤p := T.tiltMain_average
  have hvB : avgReal v≤l^2 := T.curveLinear_weighted_bound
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


end CircleContext
end
end PPT.Concrete


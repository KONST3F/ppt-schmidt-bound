
import PPT.Concrete.MixedDirections

/-! The complete pointwise mixed bound for actual matrices. -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia PencilCoeff
noncomputable section

variable {n m : ℕ}

def mixedK (n : ℕ) (M : CMat n) (z : ℝ) :=
  ((n:ℝ)/((n:ℝ)-2))^n*Real.exp (2*z)*inverseTilt n M z

def mixedDamp (Y : Fin (m+1) → CMat n) (θ : ℝ) (v : PencilCoeff.Data (m+1)) :=
  ((n:ℂ)-2)*PencilCoeff.ip Y (base θ) v

def curveLinear (Y : Fin (m+1) → CMat n) (θ : ℝ) (R : CMat n) :=
  (R*turningMatrix (Y 0) θ).trace - mixedDamp Y θ (turn θ)

private theorem mixed_circle_avg_bound (Y : Fin (m+1) → CMat n) (hdisk : DiskTest Y)
    (hn : 2<n) (θ : ℝ) (R : CMat n) (hR : circleMatrix (Y 0) θ*R=1)
    (hM : (circleMatrix (Y 0) θ).det ≠ 0)
    (v : PencilCoeff.Data (m+1)) (hv : q Y v=2) (η : ℝ) (hη : η^2=1/((n:ℝ)-2)) :
    avgReal (fun t => Complex.normSq (analyticLine (R*plain Y v) (mixedDamp Y θ v)
      (wave η t))) ≤ mixedK n (circleMatrix (Y 0) θ) (circleTilt (Y 0) θ) := by
  let M := circleMatrix (Y 0) θ
  let B := plain Y v
  let z₀ := circleTilt (Y 0) θ
  let c := PencilCoeff.ip Y (base θ) v
  let K := mixedK n M z₀
  let u := base (m:=m) θ
  have hn0 : 0<n := by omega
  have hline (ζ : ℂ) : plain Y (plus u (scaled ζ v))=M+ζ • B := by rw [plain_affine,plain_base]
  have hQ (ζ : ℂ) : q Y (plus u (scaled ζ v))=1-z₀+2*(c*ζ).re+2*Complex.normSq ζ := by
    rw [q_affine,q_base,hv]
  have hpoint (t : ℝ) :
      Complex.normSq (analyticLine (R*B) (mixedDamp Y θ v) (wave η t)) ≤ K := by
    let ζ := wave η t
    let uv := plus u (scaled ζ v)
    have h := determinant_majorant Y hdisk uv.a uv.v hn0
    change 0 ≤ q Y uv ∧ ‖(plain Y uv).det‖^2 ≤ (q Y uv)^n at h
    change 0 ≤ q Y (plus u (scaled ζ v)) ∧
        ‖(plain Y (plus u (scaled ζ v))).det‖^2 ≤ (q Y (plus u (scaled ζ v)))^n at h
    rw [hline,hQ,Complex.sq_norm] at h
    have hr : Complex.normSq ζ=1/((n:ℝ)-2) := by
      change Complex.normSq (wave η t)=_
      rw [← Complex.sq_norm,wave_norm,sq_abs,hη]
    exact mixed_analytic_line hn M R B z₀ c ζ hR hM hr h.1 h.2
  have hc : Continuous (fun t => Complex.normSq (analyticLine (R*B) (mixedDamp Y θ v) (wave η t))) := by
    apply Complex.continuous_normSq.comp
    unfold analyticLine
    exact (continuous_const.add ((wave_continuous η).smul continuous_const)).matrix_det.mul
      (Complex.continuous_exp.comp (continuous_const.mul (wave_continuous η)))
  have hb := avgReal_mono hc (show Continuous (fun _ : ℝ => K) from continuous_const) hpoint
  have he := avgReal_scale K (fun _ => 1)
  simp only [mul_one,avgReal_one] at he
  rwa [he] at hb

theorem pointwise_mixed (Y : Fin (m+1) → CMat n) (hdisk : DiskTest Y)
    (hn : 2<n) (θ : ℝ) (R : CMat n) (hR : circleMatrix (Y 0) θ*R=1)
    (hM : (circleMatrix (Y 0) θ).det ≠ 0)
    (hz : 0<1+circleTilt (Y 0) θ) (i : Fin (m+1)) :
    let M := circleMatrix (Y 0) θ
    let L := turningMatrix (Y 0) θ
    let z := circleTilt (Y 0) θ
    let w := 1/((n:ℝ)-2)
    w^2*Complex.normSq (resolventTracePair R L (Y i)) ≤
      (mixedK n M z-1)*(1+z+w*Complex.normSq (curveLinear Y θ R)) := by
  let M := circleMatrix (Y 0) θ
  let L := turningMatrix (Y 0) θ
  let z := circleTilt (Y 0) θ
  let ξ := Real.sqrt (1+z)
  let w := 1/((n:ℝ)-2)
  let η := Real.sqrt w
  have hξ : 0<ξ := Real.sqrt_pos.mpr hz
  have hxisq : ξ^2=1+z := Real.sq_sqrt hz.le
  have hξC : (ξ:ℂ)≠0 := by exact_mod_cast hξ.ne'
  have hnR : (2:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hw : 0<w := one_div_pos.mpr (sub_pos.mpr hnR)
  have hη : η^2=w := Real.sq_sqrt hw.le
  let u : PencilCoeff.Data (m+1) := scaled ((ξ:ℂ)⁻¹) (turn θ)
  let U := plain Y u
  have hu : q Y u=1 := by
    unfold u
    rw [q_scale,q_turn,map_inv₀,Complex.normSq_ofReal]
    change (1+z)*(ξ*ξ)⁻¹=1
    rw [← pow_two,hxisq,mul_inv_cancel₀ hz.ne']
  have hU : U=(ξ:ℂ)⁻¹ • L := by
    unfold U u
    rw [plain_scale,plain_turn]
  obtain ⟨e,he,he'⟩ := phase_quadrature (PencilCoeff.ip Y u (tail i))
  let v := scaled e (tail i)
  let V := plain Y v
  have hv : q Y v=1 := by
    change q Y (scaled e (tail i))=1
    rw [q_scale,q_tail,he,mul_one]
  have hV : V=e • Y i := by
    change plain Y (scaled e (tail i))=e • Y i
    rw [plain_scale,plain_tail]
  have hUV : (PencilCoeff.ip Y u v).re=0 := by
    change (PencilCoeff.ip Y u (scaled e (tail i))).re=0
    rw [ip_scale,he']
  have hp : q Y (plus u v)=2 := by
    have h := q_affine Y u v 1
    rw [hu,hv,Complex.normSq_one,mul_one,mul_one,hUV] at h
    simpa [plus,scaled,one_add_one_eq_two] using h
  have hm : q Y (minus u v)=2 := by
    have h := q_affine Y u v (-1)
    rw [hu,hv,Complex.normSq_neg,Complex.normSq_one,mul_neg_one,Complex.neg_re,hUV] at h
    simpa [PencilCoeff.minus,plus,scaled,sub_eq_add_neg,one_add_one_eq_two] using h
  let b := mixedDamp Y θ u
  let c := mixedDamp Y θ v
  have h₁ := (scaledBessel R (plain Y (plus u v)) (mixedDamp Y θ (plus u v)) η).trans
    (mixed_circle_avg_bound Y hdisk hn θ R hR hM (plus u v) hp η hη)
  have h₂ := (scaledBessel R (plain Y (minus u v)) (mixedDamp Y θ (minus u v)) η).trans
    (mixed_circle_avg_bound Y hdisk hn θ R hR hM (minus u v) hm η hη)
  have hd₁ : mixedDamp Y θ (plus u v)=b+c := by
    simp only [b,c,mixedDamp,ip_add,_root_.mul_add]
  have hd₂ : mixedDamp Y θ (minus u v)=b-c := by
    simp only [b,c,mixedDamp,ip_sub,_root_.mul_sub]
  rw [plain_add,hd₁] at h₁
  rw [plain_sub,hd₂] at h₂
  have hj := mixed_two_jets R U V b c η ξ _ h₁ h₂
  dsimp only at hj
  have hpair : (ξ:ℂ)*resolventTracePair R U V =
      e*resolventTracePair R L (Y i) := by
    rw [hU,hV]
    simp only [resolventTracePair,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    field_simp [hξC]
  have hell : (ξ:ℂ)*((R*U).trace-b) = curveLinear Y θ R := by
    unfold b mixedDamp curveLinear
    rw [hU,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,show u=scaled ((ξ:ℂ)⁻¹) (turn θ) from rfl,ip_scale]
    change (ξ:ℂ)*((ξ:ℂ)⁻¹*(R*L).trace-((n:ℂ)-2)*((ξ:ℂ)⁻¹*PencilCoeff.ip Y (base θ) (turn θ))) =
      (R*L).trace-((n:ℂ)-2)*PencilCoeff.ip Y (base θ) (turn θ)
    field_simp [hξC]
  have hS := congrArg Complex.normSq hpair
  have hT := congrArg Complex.normSq hell
  rw [Complex.normSq_mul,Complex.normSq_mul,he,one_mul,Complex.normSq_ofReal,← pow_two] at hS
  rw [Complex.normSq_mul,Complex.normSq_ofReal,← pow_two] at hT
  have hJ : w^2*(ξ^2*Complex.normSq (resolventTracePair R U V)) ≤
      (mixedK n M z-1)*(ξ^2+w*(ξ^2*Complex.normSq ((R*U).trace-b))) := by
    rw [← hη]
    convert hj using 1 <;> ring
  rw [hS,hT,hxisq] at hJ
  exact hJ

end
end PPT.Concrete


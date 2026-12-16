import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import PPT.Concrete.Scalars
import PPT.AngularMode

/-!
# Ordinary angular mean over the complex numbers

The extension to all functions is purely algebraic. It agrees with the
normalized interval integral on continuous functions, which are exactly
the tests used by the angular pencil. In particular no false claim of
Bochner-integral additivity on nonintegrable inputs is used.
-/

namespace PPT.Concrete

open MeasureTheory
open scoped ComplexConjugate
open PPT.Inertia PPT.Bridge.Exchange
open PPT.Bridge.Harmonics

noncomputable section

def avgReal (f : ℝ → ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, f t

def avgComplex (f : ℝ → ℂ) : ℂ :=
  ((↑((2*Real.pi)⁻¹) : ℂ)) * ∫ t in -Real.pi..Real.pi, f t

def continuousSubspace : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun _c _ hf => continuous_const.mul hf

private theorem angular_integrable {f : ℝ → ℂ} (hf : Continuous f) :
    IntervalIntegrable f volume (-Real.pi) Real.pi := hf.intervalIntegrable _ _

def continuousMean : continuousSubspace →ₗ[ℂ] ℂ where
  toFun f := avgComplex f.1
  map_add' f g := by
    have hf : Continuous f.1 := f.2
    have hg : Continuous g.1 := g.2
    change avgComplex (fun t => f.1 t+g.1 t) = avgComplex f.1+avgComplex g.1
    unfold avgComplex
    rw [intervalIntegral.integral_add (angular_integrable hf) (angular_integrable hg),_root_.mul_add]
  map_smul' c f := by
    change avgComplex (fun t => c*f.1 t) = c*avgComplex f.1
    unfold avgComplex
    rw [intervalIntegral.integral_const_mul]
    ring

private def linearMean : (ℝ → ℂ) →ₗ[ℂ] ℂ :=
  Classical.choose continuousMean.exists_extend

private theorem linearMean_agrees {f : ℝ → ℂ} (hf : Continuous f) :
    linearMean f = avgComplex f := by
  let v : continuousSubspace := ⟨f,hf⟩
  have hh := LinearMap.congr_fun (Classical.choose_spec continuousMean.exists_extend) v
  exact hh

def ordinaryAverage : Average ℝ ℂ where
  eval := linearMean
  zero := linearMean.map_zero
  add := fun f g => linearMean.map_add f g
  scale := fun c f => linearMean.map_smul c f

theorem ordinary_agrees {f : ℝ → ℂ} (hf : Continuous f) :
    ordinaryAverage.eval f = avgComplex f := linearMean_agrees hf

theorem ordinary_average_real {f : ℝ → ℝ} (hf : Continuous f) :
    ordinaryAverage.eval (fun t => (f t : ℂ)) = (avgReal f : ℂ) := by
  rw [ordinary_agrees (f := fun t => (f t : ℂ)) (Complex.continuous_ofReal.comp hf)]
  unfold avgComplex avgReal
  rw [intervalIntegral.integral_ofReal,Complex.ofReal_mul]

theorem ordinary_average_re {f : ℝ → ℂ} (hf : Continuous f) :
    (ordinaryAverage.eval f).re = avgReal (fun t => (f t).re) := by
  rw [ordinary_agrees hf]
  unfold avgComplex avgReal
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h := intervalIntegral.intervalIntegral_re (angular_integrable hf)
  exact congrArg (fun z : ℝ => (2*Real.pi)⁻¹*z) h.symm

theorem ordinary_average_reflect {f : ℝ → ℂ} (hf : Continuous f) :
    ordinaryAverage.eval (fun t => f (-t)) = ordinaryAverage.eval f := by
  rw [ordinary_agrees (f := fun t => f (-t)) (hf.comp continuous_neg),ordinary_agrees hf]
  unfold avgComplex
  rw [intervalIntegral.integral_comp_neg,neg_neg]

theorem avgReal_reflect (f : ℝ → ℝ) : avgReal (fun t => f (-t)) = avgReal f := by
  unfold avgReal
  rw [intervalIntegral.integral_comp_neg,neg_neg]

theorem avgReal_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ avgReal f := by
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg_of_forall hab hf)

theorem avgReal_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ t, f t ≤ g t) : avgReal f ≤ avgReal g := by
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hfg)
    (by positivity)

theorem avgReal_one : avgReal (fun _ => 1) = 1 := by
  unfold avgReal
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
  rw [show Real.pi-(-Real.pi) = 2*Real.pi by ring]
  exact inv_mul_cancel₀ (by positivity)

def ordinaryTest : TestMean ordinaryAverage where
  regular f := Continuous f
  regular_const _ := continuous_const
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg
  «conj» hf := RCLike.continuous_conj.comp hf
  inv hf hn := hf.inv₀ hn
  unital := by simpa only [Complex.ofReal_one,avgReal_one] using
    ordinary_average_real (f:=fun _ => 1) continuous_const
  star {f} hf := by
    change ordinaryAverage.eval (fun t => star (f t)) = star (ordinaryAverage.eval f)
    rw [ordinary_agrees (f := fun t => star (f t)) (RCLike.continuous_conj.comp hf),ordinary_agrees hf]
    unfold avgComplex
    rw [star_mul]
    simp only [Complex.star_def,Complex.conj_ofReal, mul_comm]
    have h := intervalIntegral.intervalIntegral_conj (μ:=volume) (f:=f) (a:=-Real.pi) (b:=Real.pi)
    rw [h]
  positive {f} hf := by
    have hu : Continuous (fun t => Complex.normSq (f t)) :=
      Complex.continuous_normSq.comp hf
    simp only [square_complex,ordinary_average_real hu]
    apply cone_squares
    rw [cone_complex_iff,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,avgReal_nonneg (fun _ => Complex.normSq_nonneg _)⟩

theorem ordinary_pointwise (f : ℝ → ℂ) (hf : Continuous f)
    (h : ∀ t, 0 ≤ (f t).re) : 0 ≤ (ordinaryAverage.eval f).re := by
  rw [ordinary_average_re hf]
  exact avgReal_nonneg h

def cosAngle (t : ℝ) : ℂ := (Real.cos t : ℂ)
def sinAngle (t : ℝ) : ℂ := (Real.sin t : ℂ)*Complex.I

private theorem cosAngle_reg : Continuous cosAngle :=
  Complex.continuous_ofReal.comp Real.continuous_cos

private theorem sinAngle_reg : Continuous sinAngle :=
  (Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const

theorem cosAngle_conj (t : ℝ) : PPT.bar (cosAngle t) = cosAngle t := by
  rw [cosAngle,bar_complex,Complex.star_def,Complex.conj_ofReal]

theorem sinAngle_conj (t : ℝ) : PPT.bar (sinAngle t) = -sinAngle t := by
  rw [sinAngle,bar_complex,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

theorem real_circle (t : ℝ) :
    cosAngle t*cosAngle t-sinAngle t*sinAngle t = 1 := by
  have hi := Complex.I_mul_I
  have h : (Real.cos t : ℂ)*(Real.cos t : ℂ)+(Real.sin t : ℂ)*(Real.sin t : ℂ)=1 := by
    exact_mod_cast (by simpa only [pow_two] using Real.cos_sq_add_sin_sq t)
  unfold cosAngle sinAngle
  linear_combination h - ((Real.sin t : ℂ)*(Real.sin t : ℂ))*hi

theorem ordinary_exp_wave (k : ℕ) (hk : k ≠ 0) :
    ordinaryAverage.eval (fun t => Complex.exp (((k:ℂ)*Complex.I)*(t:ℂ))) = 0 := by
  have hkn : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have he : (((k:ℂ)*Complex.I)) ≠ 0 := mul_ne_zero hkn Complex.I_ne_zero
  have hr : Continuous (fun t : ℝ => Complex.exp (((k:ℂ)*Complex.I)*(t:ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [ordinary_agrees hr]
  unfold avgComplex
  rw [_root_.integral_exp_mul_complex he,Complex.ofReal_neg]
  have hπ : Complex.exp (Complex.I*(Real.pi:ℂ)) = -1 := by
    rw [mul_comm,Complex.exp_pi_mul_I]
  have hπ' : Complex.exp (Complex.I*(-(Real.pi:ℂ))) = -1 := by
    rw [mul_neg,Complex.exp_neg,hπ, inv_neg,inv_one]
  rw [mul_assoc,mul_assoc,Complex.exp_nat_mul,Complex.exp_nat_mul,hπ,hπ',sub_self,zero_div,mul_zero]

theorem ordinary_harmonic (e : Bool) (k : ℕ) :
    ordinaryAverage.eval (fun t => ((cosAngle t-signK e*sinAngle t)^2)^(k+1)) = 0 := by
  let n := 2*(k+1)
  have hn : n ≠ 0 := by dsimp only [n]; omega
  have hBase (t : ℝ) : cosAngle t+sinAngle t = Complex.exp ((t:ℂ)*Complex.I) := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,←Complex.ofReal_sin]
    rfl
  have hEq (t : ℝ) :
      ((cosAngle t-signK false*sinAngle t)^2)^(k+1) =
        Complex.exp (((n:ℂ)*Complex.I)*(t:ℂ)) := by
    have hh : cosAngle t-signK false*sinAngle t = cosAngle t+sinAngle t := by
      simp only [signK,Bool.false_eq_true,ite_false,neg_one_mul,sub_neg_eq_add]
    rw [hh,hBase,← pow_mul,← Complex.exp_nat_mul]
    congr 1
    change (↑n:ℂ)*((t:ℂ)*Complex.I) = _
    ring
  cases e
  · rw [funext hEq]
    exact ordinary_exp_wave n hn
  · have href (t : ℝ) :
        cosAngle t-signK true*sinAngle t = cosAngle (-t)-signK false*sinAngle (-t) := by
      simp [signK,cosAngle,sinAngle,Real.cos_neg,Real.sin_neg]
    simp only [href,hEq]
    have hc : Continuous (fun t : ℝ => Complex.exp (((n:ℂ)*Complex.I)*(t:ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [ordinary_average_reflect (f := fun t => Complex.exp (((n:ℂ)*Complex.I)*(t:ℂ))) hc]
    exact ordinary_exp_wave n hn

def ordinaryAngles : Angles ordinaryAverage where
  toTestMean := ordinaryTest
  c := cosAngle
  q := sinAngle
  hc := cosAngle_conj
  hq := sinAngle_conj
  ht := real_circle
  rc := cosAngle_reg
  rq := sinAngle_reg
  harmonic := ordinary_harmonic

end
end PPT.Concrete


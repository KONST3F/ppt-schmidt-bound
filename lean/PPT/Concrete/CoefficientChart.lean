import PPT.Concrete.BandPairing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section

theorem concrete_complete : Complete complexCoordinates := fun p => ⟨cplx p, read_cplx p⟩

theorem scalarOf_eq (x : ℝ) : scalarOf complexCoordinates concrete_complete x = (x:ℂ) := by
  apply Complex.ext
  · exact pairOf_re complexCoordinates concrete_complete x 0
  · exact pairOf_im complexCoordinates concrete_complete x 0

def chartCenter (c e Q : ℝ) := pairOf complexCoordinates concrete_complete (c/Q) (-e/Q)
def chartRadius (o : ℂ) (ρ : ℝ) := rad complexCoordinates o ρ

def chartMap (o : ℂ) (ρ : ℝ) (w : ℂ) :=
  CircleRat.val w (diskParam complexCoordinates concrete_complete o ρ)

theorem chartMap_formula (o : ℂ) (ρ : ℝ) (w : ℂ) :
    chartMap o ρ w = ((ρ/chartRadius o ρ : ℝ):ℂ)* (w*(1+pole complexCoordinates concrete_complete o ρ*w)⁻¹) := by
  unfold chartMap
  rw [disk_val,scaleK,rhoK,rr,scalarOf_eq,scalarOf_eq,Complex.ofReal_div,div_eq_mul_inv]
  rfl

theorem chartMap_zero (o : ℂ) (ρ : ℝ) : chartMap o ρ 0=0 :=
  disk_zero complexCoordinates concrete_complete o ρ

theorem chartMap_deriv (o : ℂ) (ρ : ℝ) :
    HasDerivAt (chartMap o ρ) ((ρ/chartRadius o ρ : ℝ):ℂ) 0 := by
  let a := pole complexCoordinates concrete_complete o ρ
  have hd : HasDerivAt (fun w : ℂ => 1+a*w) a 0 :=
    (by simpa using ((hasDerivAt_id' (0:ℂ)).const_mul a).const_add 1)
  have he := ((hasDerivAt_id' (0:ℂ)).mul (hd.fun_inv (by simp))).const_mul ((ρ/chartRadius o ρ : ℝ):ℂ)
  have hf : chartMap o ρ = (fun w : ℂ => ((ρ/chartRadius o ρ : ℝ):ℂ) * (w*(1+a*w)⁻¹)) :=
    funext (chartMap_formula o ρ)
  rw [hf]
  convert he using 1
  simp [a]

theorem chartMap_diffOn (o : ℂ) (ρ : ℝ) (hρ : 0<ρ) :
    DifferentiableOn ℂ (chartMap o ρ) (closedBall 0 1) := by
  have h (w : ℂ) (hw : w∈closedBall 0 1) : 1+pole complexCoordinates concrete_complete o ρ*w≠0 := by
    apply chart_denom complexCoordinates concrete_complete o ρ hρ
    unfold N2
    rw [square_complex]
    change Complex.normSq w ≤ 1
    rw [Complex.normSq_eq_norm_sq]
    have hn : ‖w‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hw
    exact (by nlinarith [norm_nonneg w, mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hn)])
  rw [show chartMap o ρ = (fun w : ℂ => ((ρ/chartRadius o ρ : ℝ):ℂ)*(w*(1+pole complexCoordinates concrete_complete o ρ*w)⁻¹))
      from funext (chartMap_formula o ρ)]
  exact ((differentiableOn_id.mul
    (((differentiable_id.const_mul _).const_add 1).differentiableOn.fun_inv h))).const_mul _

theorem chartMap_on (c e Q ρ : ℝ) (hρ : 0<ρ) (w : ℂ) (hw : ‖w‖≤1) :
    let r := chartMap (chartCenter c e Q) ρ w
    Geometry.onChart r.re r.im c e Q ρ := by
  have hh : N2 complexCoordinates w ≤ 1 := by
    unfold N2
    rw [square_complex]
    change Complex.normSq w ≤ 1
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w,mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hw)]
  exact chart_on complexCoordinates concrete_complete ρ hρ c e Q w hh

theorem chartRadius_eq (c e Q ρ : ℝ) :
    chartRadius (chartCenter c e Q) ρ = Roots.root (ρ+Geometry.sqNorm (c/Q) (e/Q)) := by
  unfold chartRadius rad N2 chartCenter Geometry.sqNorm
  rw [complexCoordinates.norm,pairOf_re,pairOf_im,neg_div,neg_sq]

theorem chartMap_first_test (o : ℂ) (ρ : ℝ) (hρ : 0<ρ) {w : ℂ} (hw : ‖w‖=1) :
    let r := chartMap o ρ w
    complexCoordinates.re (PPT.Trace.sq r)-ρ=(2*conj o*r).re := by
  have hh : N2 complexCoordinates w=1 := by
    unfold N2
    rw [square_complex]
    change Complex.normSq w=1
    rw [Complex.normSq_eq_norm_sq,hw,one_pow]
  exact chart_zero_test complexCoordinates concrete_complete o ρ hρ w hh

variable {n : Nat}

theorem firstTest_complex (D B : PPT.Singular.Matrix n ℂ) (r : ℂ) :
    firstTest complexCoordinates D B r = (r*center D B).re := rfl

theorem secondTest_complex (B : PPT.Singular.Matrix n ℂ) (r : ℂ) :
    secondTest complexCoordinates B r = (r^2*traceSq B).re := by
  unfold secondTest traceSq
  rw [PPT.Inertia.mul_smul,PPT.Inertia.smul_mul,PPT.Inertia.tr_smul,PPT.Inertia.tr_smul]
  change ((r*(r*PPT.Trace.tr _ _))).re = _
  rw [← mul_assoc,pow_two]

def corrective (D B : PPT.Singular.Matrix n ℂ) (o : ℂ) (x y v : ℝ) (r : ℂ) :=
  (x:ℂ)*(2*conj o*r) + (y:ℂ)*(r*center D B) + (v:ℂ)*(r^2*traceSq B)

theorem corrective_zero (D B : PPT.Singular.Matrix n ℂ) (o : ℂ) (x y v : ℝ) :
    corrective D B o x y v 0=0 := by simp [corrective]

theorem corrective_diff (D B : PPT.Singular.Matrix n ℂ) (o : ℂ) (x y v : ℝ) :
    Differentiable ℂ (corrective D B o x y v) := by unfold corrective; fun_prop

theorem corrective_cancellation (D B : PPT.Singular.Matrix n ℂ) (o : ℂ)
    (ρ x y v : ℝ) (hρ : 0<ρ) {w : ℂ} (hw : ‖w‖=1) :
    let r := chartMap o ρ w
    (corrective D B o x y v r).re =
      x*(complexCoordinates.re (PPT.Trace.sq r)-ρ) +
      y*firstTest complexCoordinates D B r + v*secondTest complexCoordinates B r := by
  dsimp only
  rw [firstTest_complex,secondTest_complex,chartMap_first_test o ρ hρ hw]
  unfold corrective
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end
end PPT.Concrete


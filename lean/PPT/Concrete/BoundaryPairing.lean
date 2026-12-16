import PPT.Concrete.CoefficientChart
import PPT.Concrete.Contour

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section

variable {n : Nat}

def chartSet (c e Q ρ : ℝ) : Set ℂ :=
  {r | Geometry.onChart r.re r.im c e Q ρ}

theorem chartMap_maps (c e Q ρ : ℝ) (hp : 0<ρ) :
    MapsTo (chartMap (chartCenter c e Q) ρ) (closedBall 0 1) (chartSet c e Q ρ) :=
  fun w hw => chartMap_on c e Q ρ hp w (by simpa [mem_closedBall,dist_zero_right] using hw)

theorem real_pairing_support (D B : PPT.Singular.Matrix n ℂ)
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ) (c e Q ρ : ℝ) (hρ : 0<ρ)
    (z : ℂ → Fin n → ℂ) (P : Bool → Nat → ℂ → ℂ) (G : Bool → Nat → ℂ → ℂ)
    (hG : ∀ b j, DifferentiableOn ℂ (G b j) (chartSet c e Q ρ))
    (hD : ∀ b j, HasDerivAt (G b j) (cplx (d b j)) 0)
    (hV : ∀ b j r, r ∈ chartSet c e Q ρ →
      G b j r = ∑ i, if b=positiveSide (z r i).re then P b j (z r i) else 0)
    (hC : ∀ w : ℂ, ‖w‖=1 →
      let r := chartMap (chartCenter c e Q) ρ w
      Components complexCoordinates D B r (z r)
        (fun i j => PPT.Finite.Phase.read complexCoordinates (conj w*P (positiveSide (z r i).re) j (z r i)))) :
    CauchySupport complexCoordinates D B d c e Q ρ := by
  intro N x y v
  let o := chartCenter c e Q
  let φ := chartMap o ρ
  let F (w : ℂ) := payoffBand N d (fun b j => G b j (φ w)) + w*corrective D B o x y v (φ w)
  have hp0 : φ 0=0 := chartMap_zero o ρ
  have hp := chartMap_deriv o ρ
  have hpD := chartMap_diffOn o ρ hρ
  have hFD : DifferentiableOn ℂ F (closedBall 0 1) :=
    ((payoff_diffOn N d hG).comp hpD (chartMap_maps c e Q ρ hρ)).add
      (differentiableOn_id.mul ((corrective_diff D B o x y v).comp_differentiableOn hpD))
  have hd := (payoff_deriv N d hD).comp_of_eq 0 hp hp0.symm
  have hq := (corrective_diff D B o x y v 0).hasDerivAt.comp_of_eq 0 hp hp0.symm
  have hwq := (hasDerivAt_id' 0).mul hq
  have hF0 : HasDerivAt F
      (payoffBand N d (fun b j => cplx (d b j)) * ((ρ/chartRadius o ρ : ℝ):ℂ)) 0 := by
    convert hd.add hwq using 1
    · rfl
    · simp [Function.comp_apply,chartMap_zero,corrective_zero]
  obtain ⟨w,hw,hb⟩ := cauchy_support_unit hFD
  let r := φ w
  have hr : r ∈ chartSet c e Q ρ := chartMap_on c e Q ρ hρ w hw.le
  let p : Fin n → Nat → PPT.Finite.Phase.C ℝ :=
    fun i j=>PPT.Finite.Phase.read complexCoordinates
      (conj w*P (positiveSide (z r i).re) j (z r i))
  refine ⟨r,z r,p,hr,hC w hw,?_⟩
  have hw1 : conj w*w=1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one]
  have hb' : (conj w*F w).re = boundaryPair complexCoordinates N d (z r) p +
      x*(complexCoordinates.re (PPT.Trace.sq r)-ρ) +
      y*firstTest complexCoordinates D B r + v*secondTest complexCoordinates B r := by
    have hh : (fun b j => G b j (φ w)) =
        fun b j => ∑ i, if b=positiveSide (z r i).re then P (positiveSide (z r i).re) j (z r i) else 0 := by
      funext b j
      rw [hV b j r hr]
      exact Finset.sum_congr rfl fun i _=> by
        by_cases he : b=positiveSide (z r i).re <;> simp [he]
    change (conj w*(payoffBand N d (fun b j => G b j (φ w)) + w*corrective D B o x y v (φ w))).re = _
    rw [_root_.mul_add,← mul_assoc (conj w) w,hw1,one_mul,hh,Complex.add_re,
      payoff_rotate N d w (z r) (fun i j => P (positiveSide (z r i).re) j (z r i)),
      corrective_cancellation D B o ρ x y v hρ hw]
    simp only [← add_assoc, r, p, φ]
  have hleft : (deriv F 0).re = combined N d * (ρ/chartRadius o ρ) := by
    rw [hF0.deriv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      payoff_self]
  rw [hleft,hb'] at hb
  have hR : 0<chartRadius o ρ := rad_pos complexCoordinates o ρ hρ
  have hh := mul_le_mul_of_nonneg_right hb hR.le
  rw [← mul_div_assoc,div_mul_cancel₀ _ hR.ne'] at hh
  rw [← chartRadius_eq]
  exact (by simpa only [mul_comm] using hh)

end
end PPT.Concrete

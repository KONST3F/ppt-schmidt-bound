import PPT.Concrete.Scalars
import PPT.Finite.CircleUniform
import Mathlib.Analysis.Complex.Basic

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section

def eps (e : Bool) : ℂ := signK e
def signHalf (e : Bool) : Set ℂ := {z | 0 < (eps e*z).re}
def contourCenterR (a U : ℝ) : ℝ := (2+U)/a+a
def contourRadius (a U : ℝ) : ℝ := contourCenterR a U-a/2
def contourCenter (e : Bool) (a U : ℝ) : ℂ := eps e * (contourCenterR a U : ℂ)

theorem eps_square (e : Bool) : eps e * eps e=1 := by cases e <;> simp [eps,signK]
theorem eps_norm (e : Bool) : ‖eps e‖=1 := by cases e <;> simp [eps,signK]

theorem signHalf_open (e : Bool) : IsOpen (signHalf e) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul continuous_id))

theorem oriented_magnitude {z : ℂ} (e : Bool) (he : e=positiveSide z.re) :
    (eps e*z).re=magnitude z.re := by
  subst e
  unfold eps positiveSide magnitude
  change ((if decide (0<z.re) then (1:ℂ) else (-1))*z).re = _
  by_cases hh : 0<z.re
  · simp [hh,not_lt.mpr hh.le]
  · have hz := le_of_not_gt hh
    by_cases h : z.re<0
    · simp [hh,h]
    · have h' : z.re=0 := by linarith
      simp [h']

theorem signed_cayley_coords (z : ℂ) :
    let e := positiveSide z.re
    Complex.normSq (cayley (eps e*z)) = Geometry.qnorm (magnitude z.re) (z.im^2) ∧
    (cayley (eps e*z)).re = Geometry.qreal (magnitude z.re) (z.im^2) := by
  let e := positiveSide z.re
  have hre := oriented_magnitude e (z := z) rfl
  have him : (eps e*z).im^2=z.im^2 := by cases e <;> simp [eps,signK]
  have hnorm (q : ℂ) : Complex.normSq q=q.re^2+q.im^2 := by simp [Complex.normSq_apply,pow_two]
  have h1 : Complex.normSq (1+eps e*z) = Geometry.denominator (magnitude z.re) (z.im^2) := by
    simp only [hnorm,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add,hre,him,
      Geometry.denominator]
    ring
  have h2 : Complex.normSq (1-eps e*z) = Geometry.numerator (magnitude z.re) (z.im^2) := by
    simp only [hnorm,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub,hre,neg_sq,him,
      Geometry.numerator]
    ring
  change Complex.normSq ((1-eps e*z)/(1+eps e*z)) = _ ∧ (((1-eps e*z)/(1+eps e*z))).re = _
  constructor
  · rw [Complex.normSq_div,h2,h1,Geometry.qnorm]
  · rw [Complex.div_re,h1,Geometry.qreal]
    simp only [Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
      Complex.one_re,Complex.one_im,zero_add,zero_sub,hre]
    rw [← him]
    ring

theorem signed_cayley_unit {z : ℂ} (e : Bool) (h : z∈signHalf e) : ‖cayley (eps e*z)‖<1 := by
  have hh := signed_cayley complexCoordinates (eps e*z) h
  have hp : Complex.normSq (cayley (eps e*z)) < 1 := by
    simpa only [complexCoordinates,square_complex,Complex.ofReal_re] using hh
  rw [Complex.normSq_eq_norm_sq] at hp
  nlinarith [norm_nonneg (cayley (eps e*z))]

theorem signed_dist (e : Bool) (v : ℝ) (z : ℂ) :
    ‖eps e * z - (v:ℂ)‖ = dist z (eps e*(v:ℂ)) := by
  rw [Complex.dist_eq]
  calc
    ‖eps e*z-(v:ℂ)‖ = ‖eps e*(z-eps e*(v:ℂ))‖ := by
      rw [_root_.mul_sub,← mul_assoc,eps_square,one_mul]
    _ = _ := by simp only [norm_mul,eps_norm,one_mul]

theorem contour_center_a {a U : ℝ} (ha : 0<a) (hU : 0≤U) :
    a < contourCenterR a U := by
  unfold contourCenterR
  linarith [div_pos (by linarith : 0<2+U) ha]

theorem contour_positive {a U : ℝ} (ha : 0<a) (hU : 0≤U) :
    0 < contourRadius a U := by
  unfold contourRadius
  linarith [contour_center_a ha hU]

theorem contour_half {a U : ℝ} (ha : 0<a) (_hU : 0≤U) (e : Bool) :
    closedBall (contourCenter e a U) (contourRadius a U) ⊆ signHalf e := by
  intro z hz
  have he := mem_closedBall.mp hz
  rw [contourCenter,← signed_dist] at he
  have hl' : -‖eps e*z-(contourCenterR a U:ℂ)‖ ≤ (eps e*z-(contourCenterR a U:ℂ)).re :=
    le_trans (neg_le_neg (abs_re_le_norm _)) (neg_abs_le _)
  rw [Complex.sub_re,Complex.ofReal_re] at hl'
  unfold contourRadius at he
  change 0<(eps e*z).re
  linarith

theorem contour_encloses {a U : ℝ} (ha : 0<a) (hU : 0≤U)
    (e : Bool) {z : ℂ} (hz : a ≤ magnitude z.re) (hn : Complex.normSq z ≤ 1+U)
    (he : e=positiveSide z.re) :
    z ∈ ball (contourCenter e a U) (contourRadius a U) := by
  have hc : contourCenterR a U*a=2+U+a^2 := by unfold contourCenterR; field_simp [ha.ne']
  have hs : Complex.normSq (eps e*z) = Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,eps_norm,one_mul]
  have hr := oriented_magnitude e (z := z) he
  have hC : 0 ≤ contourCenterR a U := le_of_lt (ha.trans (contour_center_a ha hU))
  have hquad : ‖eps e*z-(contourCenterR a U:ℂ)‖^2 <
      (contourRadius a U)^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hdiff : Complex.normSq (eps e*z-(contourCenterR a U:ℂ)) =
        Complex.normSq (eps e*z)-2*contourCenterR a U*(eps e*z).re+(contourCenterR a U)^2 := by
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
      ring
    rw [hdiff,hs,hr]
    unfold contourRadius
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hz),sq_nonneg a]
  rw [mem_ball,contourCenter,← signed_dist]
  exact lt_of_not_ge (fun hh => (not_lt_of_ge
    (pow_le_pow_left₀ (contour_positive ha hU).le hh 2)) hquad)

theorem contour_exists_side {a U : ℝ} (ha : 0<a) (hU : 0≤U) (e : Bool) {z : ℂ}
    (hz : a ≤ magnitude z.re) (hn : Complex.normSq z ≤ 1+U) :
    (z ∈ ball (contourCenter e a U) (contourRadius a U) ↔ e=positiveSide z.re) ∧
      z ∉ sphere (contourCenter e a U) (contourRadius a U) := by
  by_cases hm : e=positiveSide z.re
  · have hi := contour_encloses ha hU e hz hn hm
    exact ⟨⟨fun _ => hm,fun _=>hi⟩,fun h => (ne_of_lt (mem_ball.mp hi)) (mem_sphere.mp h)⟩
  · have ho : z ∉ closedBall (contourCenter e a U) (contourRadius a U) := by
      intro hh
      have hp := contour_half ha hU e hh
      unfold signHalf at hp
      change 0<(eps e*z).re at hp
      cases e
      · change 0<((-1:ℂ)*z).re at hp
        simp at hp
        exact hm (by simp [positiveSide,not_lt.mpr (by linarith : z.re ≤ 0)])
      · change 0<((1:ℂ)*z).re at hp
        simp at hp
        exact hm (by simp [positiveSide,hp])
    exact ⟨⟨fun h => False.elim (ho (ball_subset_closedBall h)),fun h => False.elim (hm h)⟩,
      fun h => ho (sphere_subset_closedBall h)⟩

end
end PPT.Concrete


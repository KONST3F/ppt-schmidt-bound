
import PPT.Concrete.PointwiseMixed
import PPT.Concrete.NormalizedTail

/-! Spectral cancellation and the linear error for the normalized pencil. -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia PencilCoeff
noncomputable section

variable {n : ℕ}

namespace NormalizedPencil

def meanLeading (P : NormalizedPencil n) : ℂ := (P.Y 0).trace/(n:ℂ)

theorem rotated_trace_spectrum (P : NormalizedPencil n) (hd : 6 ≤ n) (θ : ℝ) :
    (P.resolventNative hd θ*turningMatrix (P.Y 0) θ).trace =
      ∑ i, scalarTurn (Real.cos θ) (Real.sin θ) (P.z i) := by
  let z := fun i : Fin n => scalarTurn (Real.cos θ) (Real.sin θ) (P.z i)
  have he : P.turnNative hd θ = P.V*Matrix.diagonal z*P.W := by
    change PPT.Inertia.similar P.V P.W ((P.balanced hd).rotatedValue
       ordinaryAngles.c ordinaryAngles.q θ) = _
    rw [similar_std]
    rfl
  change _ = ∑ i, z i
  rw [Matrix.trace_mul_comm,show turningMatrix (P.Y 0) θ*P.resolventNative hd θ =
      P.turnNative hd θ from (P.turn_eq hd θ).symm, he,Matrix.trace_mul_comm (P.V*Matrix.diagonal z) P.W,
      ← Matrix.mul_assoc,P.invertibleW,Matrix.one_mul, Matrix.trace_diagonal]

theorem defect_each_nonneg (P : NormalizedPencil n) (i : Fin n) : 0 ≤ singleDefect (P.z i) := by
  rw [singleDefect_eq]
  nlinarith [P.leading_disk i,sq_nonneg (P.z i).im]

theorem defect_each_le (P : NormalizedPencil n) (i : Fin n) :
    singleDefect (P.z i) ≤ PPT.Inertia.defect complexCoordinates (P.Y 0) := by
  rw [← P.spectral_defect_eq,defect_list_fin]
  exact Finset.single_le_sum (f:=fun i => singleDefect (P.z i))
    (fun j _ => P.defect_each_nonneg j) (Finset.mem_univ _)

theorem sum_cross_im_zero (P : NormalizedPencil n) : (∑ i, (P.z i).im*(P.z i).re)=0 := by
  have hh := P.phase
  change (PPT.Inertia.traceSq (P.Y 0)).im=0 at hh
  rw [P.traceSq,sigma_sum] at hh
  have he : (∑ i, P.z i*P.z i).im=∑ i, (P.z i*P.z i).im := map_sum Complex.imLm _ _
  rw [he] at hh
  have hh' : (∑ i, (P.z i*P.z i).im) = 2*(∑ i, (P.z i).im*(P.z i).re) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Complex.mul_im]
    ring
  rw [hh'] at hh
  linarith

theorem leading_cross_bound (P : NormalizedPencil n) (θ : ℝ) :
    ‖PencilCoeff.ip P.Y (base θ) (turn θ)‖ ≤ ‖P.meanLeading‖ := by
  rw [cross_base_turn]
  have h : (Real.cos θ^2:ℝ)*(P.Y 0).trace/(n:ℂ)+
      (Real.sin θ^2:ℝ)*conj (P.Y 0).trace/(n:ℂ) =
      (Real.cos θ^2:ℝ)*P.meanLeading+(Real.sin θ^2:ℝ)*conj P.meanLeading := by
    unfold meanLeading
    rw [map_div₀ (starRingEnd ℂ),map_natCast]
    ring
  rw [h]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_conj,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _),
    ← _root_.add_mul,Real.cos_sq_add_sin_sq,one_mul]

theorem sum_linear_identity (P : NormalizedPencil n) (hd : 6 ≤ n) (θ : ℝ) :
    curveLinear P.Y θ (P.resolventNative hd θ) =
      2*PencilCoeff.ip P.Y (base θ) (turn θ)+
        ∑ i, localLinearErr (Real.cos θ) (Real.sin θ) (P.z i) := by
  let a := Real.cos θ
  let s := Real.sin θ
  let I₀ := PencilCoeff.ip P.Y (base θ) (turn θ)
  have h₁ : ∑ i, ((2*a*s*(P.z i).im*(P.z i).re:ℝ):ℂ)=0 := by
    rw [← Complex.ofReal_sum]
    have h : (∑ i, 2*a*s*(P.z i).im*(P.z i).re) =
        2*a*s*(∑ i, (P.z i).im*(P.z i).re) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h,P.sum_cross_im_zero,mul_zero,Complex.ofReal_zero]
  have h₂ : (∑ i, (((a^2:ℝ):ℂ)*P.z i+((s^2:ℝ):ℂ)*star (P.z i))) = (n:ℂ)*I₀ := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,←Finset.mul_sum]
    have htr := spectral_trace_of_char (P.Y 0) P.z P.leading_charpoly
    have hc : (∑ i, star (P.z i))=conj (∑ i, P.z i) := (map_sum (starRingEnd ℂ) _ _).symm
    rw [hc,← htr]
    unfold I₀
    rw [cross_base_turn]
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (show 0<n by omega).ne'
    dsimp only [a,s]
    field_simp [hn]
  unfold curveLinear mixedDamp
  rw [P.rotated_trace_spectrum hd θ]
  change (∑ i, scalarTurn a s (P.z i))-((n:ℂ)-2)*I₀ =
      2*I₀+∑ i, localLinearErr a s (P.z i)
  simp only [localLinearErr,Finset.sum_sub_distrib,h₁,h₂,sub_zero]
  ring

theorem curveLinear_bound (P : NormalizedPencil n) (hd : 6 ≤ n) (θ : ℝ) :
    ‖curveLinear P.Y θ (P.resolventNative hd θ)‖ ≤ 2*‖P.meanLeading‖+
      (11/10:ℝ)*∑ i, singleDefect (P.z i)/‖scalarDen (Real.cos θ) (Real.sin θ) (P.z i)‖ := by
  rw [P.sum_linear_identity hd θ]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_left (P.leading_cross_bound θ) (by norm_num))
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_div_assoc]
  exact localLinear_bound (Real.cos_sq_add_sin_sq θ) (P.eigen_re_ne_zero hd i) (P.leading_disk i)
    ((P.defect_each_le i).trans (P.defect_lt_one hd).le)

theorem leading_tilt_radius (P : NormalizedPencil n) (hd : 32 ≤ n) :
    |P.meanLeading.im| ≤ 1/8 := by
  let H := P.balanced (show 6≤n by omega)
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
  have hdR : (32:ℝ)≤(n:ℝ) := by exact_mod_cast hd
  have hnR : 0<(n:ℝ) := by linarith
  have h1 : (1/(n:ℝ))≤1/32 := by apply (div_le_div_iff₀ hnR (by norm_num)).mpr; linarith
  have hα : 0<H.α := P.alpha_pos _
  have hsmall : 2*r^2≤1/32 := hbound.trans ((mul_le_mul_of_nonneg_right
    (show 1-H.α≤1 by linarith) (one_div_nonneg.mpr hnR.le)).trans (by simpa using h1))
  rw [← hr]
  apply (sq_le_sq₀ (by rw [hr]; exact abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)).mp
  nlinarith

end NormalizedPencil
end
end PPT.Concrete


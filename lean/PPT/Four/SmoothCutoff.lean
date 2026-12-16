
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A smooth normalized cutoff for the eight scalar components of the
equivariant section. The quotient by the component norm is globally
smooth, including where the component vanishes. No forms are used. -/
namespace PPT.Four.SmoothCutoff

open Filter
open scoped BigOperators Topology
noncomputable section

variable {E E' I : Type*} [Fintype I]

def radius (F : I → E → ℂ) (j : I) (p : E) : ℝ := Complex.normSq (F j p)

def total (F : I → E → ℂ) (p : E) : ℝ := ∑ j, radius F j p

def ratio (F : I → E → ℂ) (j : I) (p : E) : ℝ := radius F j p / total F p

def chi (F : I → E → ℂ) (j : I) (p : E) : ℝ :=
  Real.smoothTransition (18*ratio F j p-1)

def amplitude (F : I → E → ℂ) (j : I) (p : E) : ℝ := chi F j p / radius F j p

variable (F : I → E → ℂ)

omit [Fintype I] in
theorem radius_eq (j : I) (p : E) :
    radius F j p = (F j p).re^2+(F j p).im^2 := by
  simp only [radius,Complex.normSq_apply,pow_two]

omit [Fintype I] in
theorem radius_nn (j : I) (p : E) : 0≤radius F j p := Complex.normSq_nonneg _

theorem total_pos_at (p : E) (h : ∃ j, F j p≠0) : 0<total F p := by
  obtain ⟨j,hj⟩ := h
  have hp : 0<radius F j p := Complex.normSq_pos.mpr hj
  exact hp.trans_le (Finset.single_le_sum (s:=Finset.univ)
    (fun i _=>radius_nn F i p) (Finset.mem_univ j))

theorem ratio_nonneg {p : E} (h : ∃ j, F j p≠0) (j : I) : 0≤ratio F j p :=
  div_nonneg (radius_nn F j p) (total_pos_at F p h).le

theorem ratio_sum {p : E} (h : ∃ j, F j p≠0) : (∑ j, ratio F j p)=1 := by
  simp only [ratio,div_eq_mul_inv,← Finset.sum_mul]
  change total F p*(total F p)⁻¹=1
  exact mul_inv_cancel₀ (total_pos_at F p h).ne'

theorem some_ratio_ge_eighth (hcard : Fintype.card I=8) {p : E} (h : ∃ j, F j p≠0) :
    ∃ j, (1/8:ℝ)≤ratio F j p := by
  by_contra! hc
  obtain ⟨i,hi⟩ := h
  have hn : (Finset.univ : Finset I).Nonempty := ⟨i,Finset.mem_univ i⟩
  have he := Finset.sum_lt_sum_of_nonempty hn (f := fun j=>ratio F j p)
    (g := fun _=>(1/8:ℝ)) (fun j _=>hc j)
  rw [ratio_sum F ⟨i,hi⟩,Finset.sum_const,Finset.card_univ,hcard] at he
  norm_num at he

theorem chi_of_low {j : I} {p : E} (h : ratio F j p≤(1/18:ℝ)) : chi F j p=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem chi_of_high {j : I} {p : E} (h : (1/9:ℝ)≤ratio F j p) : chi F j p=1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem amplitude_zero_at_zero {j : I} {p : E} (h : radius F j p=0) : amplitude F j p=0 := by
  unfold amplitude
  rw [h,div_zero]

theorem amplitude_times_radius (j : I) (p : E) : amplitude F j p*radius F j p=chi F j p := by
  by_cases h : radius F j p = 0
  · have hh : ratio F j p=0 := by unfold ratio; rw [h,zero_div]
    have hz := chi_of_low F (show ratio F j p≤(1/18:ℝ) by rw [hh]; norm_num)
    rw [h,mul_zero,hz]
  · unfold amplitude
    exact div_mul_cancel₀ _ h

theorem chi_nonneg (j : I) (p : E) : 0≤chi F j p := Real.smoothTransition.nonneg _
theorem chi_le_one (j : I) (p : E) : chi F j p≤1 := Real.smoothTransition.le_one _

theorem coefficients_of_norms_eq {G : I → E' → ℂ} {p : E} {q : E'}
    (h : ∀ j, Complex.normSq (F j p)=Complex.normSq (G j q)) (j : I) :
    chi F j p=chi G j q ∧ amplitude F j p=amplitude G j q := by
  have hh : total F p=total G q := by
    unfold total radius
    exact Finset.sum_congr rfl (fun i _=>h i)
  have he : chi F j p=chi G j q := by unfold chi ratio; rw [hh,show radius F j p=radius G j q from h j]
  exact ⟨he,by unfold amplitude; rw [he,show radius F j p=radius G j q from h j]⟩

theorem coefficients_of_values_eq {G : I → E' → ℂ} {p : E} {q : E'}
    (h : ∀ j, F j p=G j q) (j : I) :
    chi F j p=chi G j q ∧ amplitude F j p=amplitude G j q :=
  coefficients_of_norms_eq F (fun i=>congrArg Complex.normSq (h i)) j

theorem coefficients_of_phases_eq {G : I → E' → ℂ} {p : E} {q : E'} {e : I→ℂ}
    (hu : ∀ j, Complex.normSq (e j)=1) (h : ∀ j, F j p=e j*G j q) (j : I) :
    chi F j p=chi G j q ∧ amplitude F j p=amplitude G j q :=
  coefficients_of_norms_eq F (fun i=>by rw [h i,Complex.normSq_mul,hu i,one_mul]) j

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype I] in
theorem radius_contDiff (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (j : I) :
    ContDiff ℝ (⊤ : ℕ∞) (radius F j) := by
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun p => (F j p).re) :=
    Complex.reCLM.contDiff.comp (hF j)
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun p => (F j p).im) :=
    Complex.imCLM.contDiff.comp (hF j)
  unfold radius
  simp only [Complex.normSq_apply]
  exact (hre.mul hre).add (him.mul him)

theorem total_contDiff (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) :
    ContDiff ℝ (⊤ : ℕ∞) (total F) :=
  ContDiff.sum (fun i _ => radius_contDiff F hF i)

theorem ratio_contDiff (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (hN : ∀ p, ∃ j, F j p≠0) (j : I) : ContDiff ℝ (⊤ : ℕ∞) (ratio F j) :=
  (radius_contDiff F hF j).div (total_contDiff F hF) (fun p => (total_pos_at F p (hN p)).ne')

theorem chi_contDiff (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (hN : ∀ p, ∃ j, F j p≠0) (j : I) : ContDiff ℝ (⊤ : ℕ∞) (chi F j) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (ratio_contDiff F hF hN j)).sub contDiff_const)

theorem amplitude_zero_near_zero (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (hN : ∀ p, ∃ j, F j p≠0) {j : I} {p : E} (h : radius F j p=0) :
    ∀ᶠ q in 𝓝 p, chi F j q=0 ∧ amplitude F j q=0 := by
  have hp : ratio F j p=0 := by unfold ratio; rw [h,zero_div]
  have hc : ContinuousAt (ratio F j) p := (ratio_contDiff F hF hN j).continuous.continuousAt
  have he := hc.eventually (eventually_lt_nhds (show ratio F j p<1/18 by rw [hp]; norm_num))
  filter_upwards [he] with q hq
  have hh := chi_of_low F hq.le
  exact ⟨hh,by simp [amplitude,hh]⟩

theorem amplitude_contDiff (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (hN : ∀ p, ∃ j, F j p≠0) (j : I) : ContDiff ℝ (⊤ : ℕ∞) (amplitude F j) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : radius F j p=0
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((amplitude_zero_near_zero F hF hN h).mono (fun q hq=>hq.2))
  · exact (chi_contDiff F hF hN j).contDiffAt.div (radius_contDiff F hF j).contDiffAt h

theorem exists_core_neighborhood (hcard : Fintype.card I=8)
    (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (hN : ∀ p, ∃ j, F j p≠0) (p : E) :
    ∃ j, ∀ᶠ q in 𝓝 p, chi F j q=1 ∧ amplitude F j q=1/radius F j q ∧ 0<radius F j q := by
  obtain ⟨j,hj⟩ := some_ratio_ge_eighth F hcard (hN p)
  refine ⟨j,?_⟩
  have hp : 1/9<ratio F j p := lt_of_lt_of_le (by norm_num) hj
  have hc : ContinuousAt (ratio F j) p := (ratio_contDiff F hF hN j).continuous.continuousAt
  have he := hc.eventually (eventually_gt_nhds hp)
  filter_upwards [he] with q hq
  have hh : chi F j q=1 := chi_of_high F hq.le
  have hr : 0<radius F j q := by
    unfold ratio at hq
    have hy := (le_div_iff₀ (total_pos_at F q (hN q))).mp hq.le
    exact (mul_pos (by norm_num : (0:ℝ)<1/9) (total_pos_at F q (hN q))).trans_le hy
  exact ⟨hh,by unfold amplitude; rw [hh],hr⟩

/-- Smooth cutoff data made directly from the actual scalar components. -/
structure Patch (F : I → E → ℂ) : Prop where
  positive_total : ∀ p, 0<total F p
  smooth_chi : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (chi F j)
  smooth_amplitude : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (amplitude F j)
  cancellation : ∀ j p, amplitude F j p*radius F j p=chi F j p
  core : ∀ p, ∃ j, ∀ᶠ q in 𝓝 p, chi F j q=1 ∧ amplitude F j q=1/radius F j q ∧ 0<radius F j q

theorem smoothCutoffPatch (hcard : Fintype.card I=8) (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (hN : ∀ p, ∃ j, F j p≠0) : Patch F :=
  ⟨fun p=>total_pos_at F p (hN p),chi_contDiff F hF hN,amplitude_contDiff F hF hN,
    amplitude_times_radius F,exists_core_neighborhood F hcard hF hN⟩

end
end PPT.Four.SmoothCutoff


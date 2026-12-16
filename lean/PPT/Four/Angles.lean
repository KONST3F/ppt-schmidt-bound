import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.Tuple.Basic

namespace PPT.Four.Angles
open Finset
open scoped BigOperators ComplexConjugate

noncomputable def radPrefix {n : Nat} (t : Fin n → ℝ) (k : Nat) : ℝ :=
  ∏ j ∈ Finset.range k, if hj : j < n then Real.sin (t ⟨j,hj⟩) else 1

noncomputable def amp {n : Nat} (t : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  radPrefix t i.val * if hi : i.val < n then Real.cos (t ⟨i.val,hi⟩) else 1

noncomputable def phase (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
noncomputable def polar {n : Nat} (t : Fin n → ℝ) (φ : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℂ :=
  (amp t i : ℂ) * phase (φ i)

theorem prefix_succ_at {n : Nat} (t : Fin n → ℝ) (i : Fin n) :
    radPrefix t (i.val+1) = radPrefix t i.val * Real.sin (t i) := by
  simp [radPrefix,Finset.prod_range_succ,i.isLt]

theorem amp_castSucc {n : Nat} (t : Fin n → ℝ) (i : Fin n) :
    amp t i.castSucc = radPrefix t i.val * Real.cos (t i) := by
  simp [amp,i.isLt]

theorem amp_last {n : Nat} (t : Fin n → ℝ) :
    amp t (Fin.last n) = radPrefix t n := by simp [amp]

theorem prefix_zero {n : Nat} (t : Fin n → ℝ) : radPrefix t 0 = 1 := by simp [radPrefix]

theorem amp_sq_diff {n : Nat} (t : Fin n → ℝ) (i : Fin n) :
    amp t i.castSucc ^ 2 = radPrefix t i.val ^ 2 - radPrefix t (i.val+1) ^ 2 := by
  rw [amp_castSucc,prefix_succ_at]
  linear_combination (radPrefix t i.val)^2 * (Real.sin_sq_add_cos_sq (t i))

theorem amp_sq_sum {n : Nat} (t : Fin n → ℝ) :
    (∑ i : Fin (n+1), (amp t i)^2) = 1 := by
  rw [Fin.sum_univ_castSucc,amp_last]
  simp_rw [amp_sq_diff]
  have h : (∑ i : Fin n, (radPrefix t i.val ^ 2 - radPrefix t (i.val+1)^2)) =
      radPrefix t 0 ^ 2 - radPrefix t n ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => radPrefix t k ^ 2 - radPrefix t (k+1)^2) n]
    exact Finset.sum_range_sub' (fun k => radPrefix t k ^ 2) n
  rw [h,prefix_zero,one_pow]
  ring

theorem norm_phase (φ : ℝ) : ‖phase φ‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

theorem phase_add (φ ψ : ℝ) : phase (φ+ψ) = phase φ * phase ψ := by
  simp [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_period (φ : ℝ) : phase (φ + 2 * Real.pi) = phase φ := by
  rw [phase_add]
  have h : phase (2 * Real.pi) = 1 := by
    unfold phase
    simpa [Complex.ofReal_mul,mul_assoc,mul_left_comm,mul_comm] using Complex.exp_two_pi_mul_I
  rw [h,mul_one]

theorem polar_sq_norm {n : Nat} (t : Fin n → ℝ) (φ : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ‖polar t φ i‖ ^ 2 = amp t i ^ 2 := by
  rw [polar,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem polar_unit {n : Nat} (t : Fin n → ℝ) (φ : Fin (n+1) → ℝ) :
    (∑ i, ‖polar t φ i‖ ^ 2) = 1 := by simp_rw [polar_sq_norm]; exact amp_sq_sum t

theorem polar_phase_shift {n : Nat} (t : Fin n → ℝ) (φ : Fin (n+1) → ℝ)
    (s : ℝ) (i : Fin (n+1)) :
    polar t (fun j => φ j+s) i = phase s * polar t φ i := by
  simp only [polar,phase_add]
  ring

theorem dormant_phase_zero_face {n : Nat} (t : Fin n → ℝ) (i : Fin n)
    (ht : t i = 0) (φ : Fin (n+1) → ℝ) :
    polar t φ i.succ = 0 := by
  have hp : radPrefix t i.succ.val = 0 := by
    rw [show i.succ.val=i.val+1 from rfl, prefix_succ_at, ht, Real.sin_zero, mul_zero]
  have ha : amp t i.succ = 0 := by
    unfold amp
    rw [hp,zero_mul]
  simp [polar,ha]

theorem dormant_phase_upper_face {n : Nat} (t : Fin n → ℝ) (i : Fin n)
    (ht : t i = Real.pi/2) (φ : Fin (n+1) → ℝ) :
    polar t φ i.castSucc = 0 := by
  simp [polar,amp_castSucc,ht,Real.cos_pi_div_two]

theorem dormant_phase_invariance {n : Nat} (t : Fin n → ℝ) (φ ψ : Fin (n+1) → ℝ)
    (i : Fin (n+1)) (h : amp t i = 0) (he : ∀ j, j ≠ i → φ j = ψ j) :
    polar t φ = polar t ψ := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [polar,h]
  · simp [polar,he j hj]

noncomputable def angularDensity {n : Nat} (t : Fin n → ℝ) : ℝ :=
  (n.factorial : ℝ) * ∏ i : Fin n, (radPrefix t i.val)^2 * Real.sin (2*t i)

theorem angularDensity_pos {n : Nat} (t : Fin n → ℝ)
    (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i < Real.pi/2) : 0 < angularDensity t := by
  have hp (k : Nat) : 0 < radPrefix t k := by
    unfold radPrefix
    apply Finset.prod_pos
    intro j _
    split_ifs with hj
    · exact Real.sin_pos_of_pos_of_lt_pi (ht0 _) (by linarith [ht1 ⟨j,hj⟩, Real.pi_pos])
    · norm_num
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  apply mul_pos hf (Finset.prod_pos (fun i _ => mul_pos (pow_pos (hp _) _)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht0 i]) (by linarith [ht1 i]))))

theorem phase_derivative (φ : ℝ) :
    HasDerivAt phase (phase φ * Complex.I) φ := by
  have ho : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 φ := by
    change HasDerivAt (Complex.ofRealCLM : ℝ → ℂ) (Complex.ofRealCLM 1) φ
    exact (Complex.ofRealCLM.hasFDerivAt (x := φ)).hasDerivAt
  have h := (ho.mul_const Complex.I).cexp
  rw [one_mul] at h
  exact h

theorem polar_common_shift_derivative {n : Nat} (t : Fin n → ℝ) (φ : Fin (n+1) → ℝ)
    (i : Fin (n+1)) :
    HasDerivAt (fun s => polar t (fun j => φ j+s) i) (Complex.I * polar t φ i) 0 := by
  simpa only [polar_phase_shift,show phase 0 = 1 by simp [phase],one_mul] using
    (phase_derivative 0).mul_const (polar t φ i)

theorem radPrefix_smooth {n : Nat} (k : Nat) :
    ContDiff ℝ ⊤ (fun t : Fin n → ℝ => radPrefix t k) := by
  unfold radPrefix
  apply contDiff_prod
  intro j _
  by_cases hj : j < n
  · simp only [dite_eq_left hj]
    exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨j,hj⟩)
  · simp only [dite_eq_right hj]
    exact contDiff_const

theorem amp_smooth {n : Nat} (i : Fin (n+1)) :
    ContDiff ℝ ⊤ (fun t : Fin n → ℝ => amp t i) := by
  unfold amp
  apply (radPrefix_smooth i.val).mul
  by_cases hi : i.val < n
  · simp only [dite_eq_left hi]
    exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨i.val,hi⟩)
  · simp only [dite_eq_right hi]
    exact contDiff_const

theorem phase_smooth : ContDiff ℝ ⊤ phase :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem polar_smooth {n : Nat} (i : Fin (n+1)) :
    ContDiff ℝ ⊤ (fun p : (Fin n → ℝ) × (Fin (n+1) → ℝ) => polar p.1 p.2 i) := by
  exact (Complex.ofRealCLM.contDiff.comp ((amp_smooth i).comp contDiff_fst)).mul
    (phase_smooth.comp ((contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) i).comp contDiff_snd))

end PPT.Four.Angles

#print axioms PPT.Four.Angles.polar_unit
#print axioms PPT.Four.Angles.polar_common_shift_derivative
#print axioms PPT.Four.Angles.polar_smooth
#print axioms PPT.Four.Angles.dormant_phase_invariance
#print axioms PPT.Four.Angles.angularDensity_pos


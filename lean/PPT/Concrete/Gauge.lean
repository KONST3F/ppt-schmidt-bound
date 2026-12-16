import PPT.Concrete.Scalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compact normalization of finite complex coefficient vectors
-/

namespace PPT.Concrete

open Set Metric
open scoped BigOperators
noncomputable section

variable {I : Type} [Fintype I]

def mass (v : I → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem mass_nonneg (v : I → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

theorem mass_at (v : I → ℂ) (i : I) : Complex.normSq (v i) ≤ mass v := by
  classical
  exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ _)

theorem mass_pos {v : I → ℂ} (h : v ≠ 0) : 0 < mass v := by
  have h' : ∃ i, v i ≠ 0 := by
    by_contra! ht
    exact h (funext ht)
  obtain ⟨i,hi⟩ := h'
  exact (Complex.normSq_pos.mpr hi).trans_le (mass_at _ _)

theorem mass_eq_zero_iff {v : I → ℂ} : mass v = 0 ↔ v = 0 := by
  constructor
  · intro hm
    by_contra h
    exact (mass_pos h).ne' hm
  · rintro rfl
    simp [mass]

theorem mass_smul (t : ℝ) (v : I → ℂ) : mass (t • v) = t^2 * mass v := by
  unfold mass
  simp only [Pi.smul_apply, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two, Finset.mul_sum]

theorem mass_continuous : Continuous (mass : (I → ℂ) → ℝ) := by
  unfold mass
  exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

def normalizeKet (v : I → ℂ) : I → ℂ := (Real.sqrt (mass v))⁻¹ • v

theorem normalizeKet_unit {v : I → ℂ} (h : v ≠ 0) : mass (normalizeKet v) = 1 := by
  rw [normalizeKet, mass_smul, inv_pow, Real.sq_sqrt (mass_nonneg v),
    inv_mul_cancel₀ (mass_pos h).ne']

theorem unitMass_compact : IsCompact {v : I → ℂ | mass v = 1} := by
  have hc : IsClosed {v : I → ℂ | mass v = 1} := isClosed_eq mass_continuous continuous_const
  have hb : IsCompact {v : I → ℂ | ∀ i, v i ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply hb.of_isClosed_subset hc
  intro v hv i
  have h := mass_at v i
  rw [show mass v = 1 from hv, Complex.normSq_eq_norm_sq] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

end
end PPT.Concrete


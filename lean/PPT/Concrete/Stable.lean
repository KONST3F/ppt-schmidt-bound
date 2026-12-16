import PPT.Concrete.Filters
import PPT.Concrete.Eigen
import PPT.Concrete.Probe
import Mathlib.Topology.Instances.Matrix

/-! Uniform strict spectral-disk and positive-definite tests. -/

namespace PPT.Concrete

open Set Metric Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {m n : Nat} {I : Type} [Fintype I]

def combined (Y : Fin m → Matrix (Fin n) (Fin n) ℂ) (w : Fin m → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := ∑ i, w i • Y i

theorem combined_eq (Y : Fin m → Matrix (Fin n) (Fin n) ℂ) (w : Fin m → ℂ) :
    combined Y w = PPT.Singular.combination (List.finRange m) Y w := by
  ext i j
  simp only [combined, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PPT.Singular.combination,
    PPT.Trace.terms, total_fin]

theorem normSq_mass (w : Fin m → ℂ) :
    PPT.Inertia.normSq (List.finRange m) w = (mass w : ℂ) := by
  rw [PPT.Inertia.normSq, total_fin, mass, Complex.ofReal_sum]
  simp only [square_complex]

theorem combined_smul (Y : Fin m → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (w : Fin m → ℂ) :
    combined Y (t • w) = (t : ℂ) • combined Y w := by
  unfold combined
  simp only [Pi.smul_apply, Complex.real_smul, Finset.smul_sum, ← smul_smul]

theorem continuous_det_complex [DecidableEq I] : Continuous (Matrix.det : Matrix I I ℂ → ℂ) := by
  change Continuous (fun M : Matrix I I ℂ => Matrix.det M)
  simp_rw [Matrix.det_apply]
  fun_prop

theorem open_diskTest
    (Y₀ : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ p ∈ badProbe m, (combined Y₀ p.1 - p.2 • 1).det ≠ 0) :
    ∃ U : Set (Fin m → Matrix (Fin n) (Fin n) ℂ),
      IsOpen U ∧ Y₀ ∈ U ∧ ∀ Y ∈ U, PPT.Inertia.DiskTest Y := by
  let f : (Fin m → Matrix (Fin n) (Fin n) ℂ) × ((Fin m → ℂ) × ℂ) → ℂ :=
    fun p => (combined p.1 p.2.1 - p.2.2 • 1).det
  have hf : Continuous f := by
    refine continuous_det_complex.comp ?_
    unfold combined
    fun_prop
  obtain ⟨U,hU,hY₀,hj⟩ := uniform_nonzero_neighborhood Y₀ (badProbe_compact m) f hf h
  refine ⟨U,hU,hY₀,?_⟩
  intro Y hY w z hZ
  rw [normSq_mass, square_complex, ← Complex.ofReal_sub]
  apply (cone_complex_iff _).mpr
  refine ⟨Complex.ofReal_im _,?_⟩
  rw [Complex.ofReal_re, sub_nonneg]
  by_contra! hbad
  let p := mass w + Complex.normSq z
  have hp : 0 < p := by
    have := mass_nonneg w
    dsimp [p]
    linarith
  let t := (Real.sqrt p)⁻¹
  have ht : t^2 * p = 1 := by rw [show t = (Real.sqrt p)⁻¹ from rfl, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hz : Complex.normSq ((t : ℂ)*z) = t^2 * Complex.normSq z := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
  have hw : (t • w, (t : ℂ)*z) ∈ badProbe m := by
    unfold badProbe
    refine ⟨?_,?_⟩
    · change mass (t • w) + Complex.normSq ((t : ℂ)*z) = 1
      rw [mass_smul,hz,← mul_add]
      exact ht
    · change mass (t • w) ≤ Complex.normSq ((t : ℂ)*z)
      rw [mass_smul,hz]
      exact mul_le_mul_of_nonneg_left hbad.le (sq_nonneg _)
  have he : (combined Y w - z • 1).det = 0 := by
    apply eigen_det_sub_zero
    rwa [combined_eq]
  have hno := hj Y hY (t • w, (t : ℂ)*z) hw
  change (combined Y (t • w) - ((t : ℂ)*z) • 1).det ≠ 0 at hno
  apply hno
  rw [combined_smul, mul_smul, ← smul_sub, Matrix.det_smul, he, mul_zero]

end
end PPT.Concrete


import PPT.Concrete.Normalized
import PPT.Concrete.RankBridge

/-! Homogeneity: the trace-one reduction applies to the positive cone itself. -/
namespace PPT.Concrete

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {A B I : Type} {r : Nat}

theorem rankLE_smul (t : ℂ) {x : A × B → ℂ} (hx : PPT.RankLE r x) :
    PPT.RankLE r (fun i => t * x i) := by
  obtain ⟨L,R,hLR⟩ := (rankLE_iff_factor x).mp hx
  refine (rankLE_iff_factor _).mpr ⟨t • L,R,?_⟩
  rw [Matrix.smul_mul, ← hLR]
  rfl

theorem schmidt_zero [Fintype A] [Fintype B] :
    SchmidtNumberLE r (0 : Matrix (A × B) (A × B) ℂ) := by
  refine (schmidtNumberLE_iff_rank_ensemble r 0).mpr ⟨0,fun _ => 0,?_ ,Fin.elim0⟩
  simp

theorem schmidt_smul [Fintype A] [Fintype B] (t : ℝ) (ht : 0 ≤ t)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : SchmidtNumberLE r ρ) :
    SchmidtNumberLE r (t • ρ) := by
  obtain ⟨s,v,hv,hr⟩ := (schmidtNumberLE_iff_rank_ensemble r ρ).mp hρ
  let c : ℂ := (Real.sqrt t : ℂ)
  have hc : star c = c := by simp [c]
  have hcc : c*c = (t : ℂ) := by
    change (↑(Real.sqrt t) : ℂ) * ↑(Real.sqrt t) = ↑t
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt ht]
  refine (schmidtNumberLE_iff_rank_ensemble r _).mpr ⟨s,fun u p => c*v u p,fun p q => ?_,fun u => ?_⟩
  · rw [Matrix.smul_apply, Complex.real_smul, hv p q, Finset.mul_sum]
    congr 1
    funext u
    rw [star_mul, hc, ← hcc]
    ring
  · have hrank : PPT.RankLE r (v u) := rankLE_of_matrix_rank (x := v u) (hr u)
    exact rankLE_matrix_rank (x := fun p => c*v u p) (rankLE_smul c hrank)

theorem schmidt_smul_iff [Fintype A] [Fintype B] (t : ℝ) (ht : 0 < t)
    {ρ : Matrix (A × B) (A × B) ℂ} :
    SchmidtNumberLE r (t • ρ) ↔ SchmidtNumberLE r ρ := by
  constructor
  · intro hn
    have hh := schmidt_smul t⁻¹ (inv_nonneg.mpr ht.le) hn
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hh
  · exact schmidt_smul t ht.le

theorem trace_re_pos_of_nonzero [Fintype I] {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef)
    (hn : ρ ≠ 0) : 0 < ρ.trace.re := by
  have ht := Complex.nonneg_iff.mp hρ.trace_nonneg
  apply lt_of_le_of_ne ht.1
  intro h
  exact hn (hρ.trace_eq_zero_iff.mp (Complex.ext h.symm ht.2.symm))

theorem normalize_counterexample {n : Nat} (hd : 1 ≤ n)
    (ρ : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ) (hρ : ρ.PosSemidef)
    (hΓ : (partialTranspose ρ).PosSemidef) (hno : ¬ SchmidtNumberLE n ρ) :
    Nonempty (NormalizedPencil (n+1)) := by
  have hn : ρ ≠ 0 := by
    intro hz
    exact hno (hz ▸ schmidt_zero)
  let t := ρ.trace.re
  have ht : 0 < t := trace_re_pos_of_nonzero hρ hn
  let S := t⁻¹ • ρ
  have hS : S.PosSemidef := hρ.smul (inv_nonneg.mpr ht.le)
  have hSΓ : (partialTranspose S).PosSemidef := by
    rw [show S = t⁻¹ • ρ from rfl, partialTranspose_scale]
    exact hΓ.smul (inv_nonneg.mpr ht.le)
  have hSt : S.trace.re = 1 := by
    change (Matrix.trace (t⁻¹ • ρ)).re = 1
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact inv_mul_cancel₀ ht.ne'
  have hSn : ¬ SchmidtNumberLE n S := fun hs =>
    hno ((schmidt_smul_iff t⁻¹ (inv_pos.mpr ht)).mp hs)
  exact normalize_traceOne_counterexample hd S hS hSΓ hSt hSn

end
end PPT.Concrete


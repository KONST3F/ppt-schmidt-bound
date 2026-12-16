import PPT.Concrete.Matrices
import PPT.Concrete.Gauge
import PPT.Concrete.Convex
import Mathlib.Topology.Instances.Matrix

/-!
# Trace-one Schmidt hull

The convex hull of unit vector projectors with singular coefficient
matrix is exactly the trace-one section of the Schmidt number bound.
The normalization of a nonzero column absorbs its norm into the
convex weight; zero columns contribute no mass.
-/

namespace PPT.Concrete

open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

variable {I : Type} {n : Nat}

def ketProjector (v : I → ℂ) : Matrix I I ℂ := fun i j => v i * star (v j)

theorem ketProjector_zero : ketProjector (0 : I → ℂ) = 0 := by
  ext i j
  simp [ketProjector]

theorem ketProjector_smul (t : ℝ) (v : I → ℂ) :
    ketProjector (t • v) = t^2 • ketProjector v := by
  ext i j
  simp only [ketProjector, Pi.smul_apply, Complex.real_smul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_apply, Complex.ofReal_pow]
  ring

theorem ketProjector_trace [Fintype I] (v : I → ℂ) :
    (ketProjector v).trace = (mass v : ℂ) := by
  unfold Matrix.trace mass
  simp_rw [Matrix.diag_apply, ketProjector, Complex.star_def, Complex.mul_conj]
  rw [Complex.ofReal_sum]

theorem ketProjector_continuous : Continuous (ketProjector : (I → ℂ) → Matrix I I ℂ) := by
  unfold ketProjector
  fun_prop

theorem ketProjector_normalized [Fintype I] {v : I → ℂ} (h : v ≠ 0) :
    mass v • ketProjector (normalizeKet v) = ketProjector v := by
  rw [normalizeKet, ketProjector_smul, smul_smul, inv_pow, Real.sq_sqrt (mass_nonneg v),
    mul_inv_cancel₀ (mass_pos h).ne', one_smul]

abbrev PairDim (n : Nat) := Fin n × Fin n

def singularKets (n : Nat) : Set (PairDim n → ℂ) :=
  {v | mass v = 1 ∧ (coefficients v).det = 0}

def singularProjectors (n : Nat) : Set (Matrix (PairDim n) (PairDim n) ℂ) :=
  ketProjector '' singularKets n

theorem singularKets_compact (n : Nat) : IsCompact (singularKets n) := by
  have hc : Continuous (fun v : PairDim n → ℂ => (coefficients v).det) := by
    unfold coefficients
    fun_prop
  have hk : IsClosed (singularKets n) := by
    exact (isClosed_eq mass_continuous continuous_const).inter (isClosed_eq hc continuous_const)
  exact (unitMass_compact (I := PairDim n)).of_isClosed_subset hk fun _ h => h.1

theorem singularProjectors_compact (n : Nat) : IsCompact (singularProjectors n) :=
  (singularKets_compact n).image ketProjector_continuous

theorem singularHull_compact (n : Nat) :
    IsCompact (convexHull ℝ (singularProjectors n)) :=
  convexHull_compact (singularProjectors_compact n)

theorem coeff_smul (a : ℝ) (v : PairDim n → ℂ) :
    coefficients (a • v) = (a : ℂ) • coefficients v := rfl

theorem normalizeKet_singular {v : PairDim n → ℂ} (h : v ≠ 0)
    (hd : (coefficients v).det = 0) : normalizeKet v ∈ singularKets n := by
  refine ⟨normalizeKet_unit h, ?_⟩
  rw [normalizeKet, coeff_smul, Matrix.det_smul, hd, mul_zero]

theorem schmidt_traceOne_hull (ρ : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ)
    (ht : ρ.trace.re = 1) :
    SchmidtNumberLE n ρ ↔ ρ ∈ convexHull ℝ (singularProjectors (n+1)) := by
  classical
  constructor
  · intro ⟨I, F, X, hX, hR⟩
    let V : Fin F.items.length → PairDim (n+1) → ℂ := fun k i => X i (F.items.get k)
    have hρ : (∑ k, ketProjector (V k)) = ρ := by
      ext i j
      rw [Matrix.sum_apply, ← hX i j, ip_occurrences]
      rfl
    have hdet (k : Fin F.items.length) : (coefficients (V k)).det = 0 :=
      (rankLE_pred_iff_det_zero _).mp (hR _)
    have hsum : ∑ k, mass (V k) = 1 := by
      have hh := congrArg (fun M : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ => M.trace.re) hρ
      simpa only [Matrix.trace_sum, ketProjector_trace, ← Complex.ofReal_sum, Complex.ofReal_re, ht] using hh
    have hnon : ∃ k, V k ≠ 0 := by
      by_contra! h
      simp [h, mass] at hsum
    obtain ⟨k₀,hk₀⟩ := hnon
    let U : Fin F.items.length → PairDim (n+1) → ℂ :=
      fun k => if V k = 0 then normalizeKet (V k₀) else normalizeKet (V k)
    have hU (k : Fin F.items.length) : U k ∈ singularKets (n+1) := by
      unfold U
      split
      · exact normalizeKet_singular hk₀ (hdet k₀)
      · exact normalizeKet_singular (by assumption) (hdet k)
    refine mem_convexHull_of_exists_fintype (fun k => mass (V k)) (fun k => ketProjector (U k))
      (fun _ => mass_nonneg _) hsum (fun k => ⟨U k,hU k,rfl⟩) ?_
    rw [← hρ]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : V k = 0
    · simp [U, h, mass, ketProjector_zero]
    · simpa only [U, ite_eq_right h] using ketProjector_normalized h
  · intro h
    obtain ⟨I,_,w,P,hw,_,hP,hs⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose V hV hEq using hP
    let X : PairDim (n+1) → I → ℂ := fun i k => (Real.sqrt (w k) • V k) i
    refine ⟨I,frameOfFintype I,X,fun i j => ?_,fun k => ?_⟩
    · rw [ip_fintype, ← hs]
      simp only [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      change ketProjector (Real.sqrt (w k) • V k) i j = (w k • P k) i j
      rw [ketProjector_smul, Real.sq_sqrt (hw k), hEq k]
    · apply (rankLE_pred_iff_det_zero (coefficients _)).mpr
      rw [coeff_smul, Matrix.det_smul, (hV k).2, mul_zero]

end
end PPT.Concrete


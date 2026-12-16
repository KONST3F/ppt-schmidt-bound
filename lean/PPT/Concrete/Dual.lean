import PPT.Concrete.Atoms
import PPT.Concrete.DualPair
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed

/-! Hermitian trace-one separating witnesses. -/

namespace PPT.Concrete
open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate Matrix.Norms.Elementwise
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {n : Nat}

omit [DecidableEq I] in
theorem tracePair_adjoint {X : Matrix I I ℂ} (hX : X.IsHermitian) (W : Matrix I I ℂ) :
    tracePair Wᴴ X = tracePair W X := by
  have hh : star ((W * X).trace) = (Wᴴ * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, Matrix.trace_mul_comm]
  have hr := congrArg Complex.re hh
  simpa only [Complex.star_def, Complex.conj_re, tracePair] using hr.symm

def hermitianPart (W : Matrix I I ℂ) : Matrix I I ℂ :=
  (1/2 : ℝ) • (W + Wᴴ)

omit [Fintype I] [DecidableEq I] in
theorem hermitianPart_isHermitian (W : Matrix I I ℂ) : (hermitianPart W).IsHermitian := by
  unfold hermitianPart Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm Wᴴ W]
  rfl

omit [DecidableEq I] in
theorem hermitianPart_pair (W : Matrix I I ℂ) {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    tracePair (hermitianPart W) X = tracePair W X := by
  unfold hermitianPart tracePair
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
  have hh := tracePair_adjoint hX W
  unfold tracePair at hh
  rw [hh]
  ring

theorem real_linear_hermitian (f : Matrix I I ℂ →ₗ[ℝ] ℝ) :
    ∃ W : Matrix I I ℂ, W.IsHermitian ∧ ∀ X, X.IsHermitian → tracePair W X = f X := by
  refine ⟨hermitianPart (dualCoordinates f),hermitianPart_isHermitian _,fun X hX => ?_⟩
  rw [hermitianPart_pair _ hX, dualCoordinates_pair]

omit [Fintype I] [DecidableEq I] in
theorem ketProjector_isHermitian (v : I → ℂ) : (ketProjector v).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [ketProjector, Matrix.conjTranspose_apply, star_mul]

theorem projective_witness (ρ : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ)
    (hρ : ρ.IsHermitian) (ht : ρ.trace.re = 1) (hno : ¬ SchmidtNumberLE n ρ) :
    ∃ W : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ,
      W.IsHermitian ∧ tracePair W ρ < 0 ∧
      ∀ v : PairDim (n+1) → ℂ, v ≠ 0 → (coefficients v).det = 0 →
        0 < tracePair W (ketProjector v) := by
  let _ : LocallyConvexSpace ℝ (Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ) :=
    (inferInstance : LocallyConvexSpace ℝ (PairDim (n+1) → PairDim (n+1) → ℂ))
  have hno' : ρ ∉ convexHull ℝ (singularProjectors (n+1)) :=
    fun h => hno ((schmidt_traceOne_hull ρ ht).mpr h)
  obtain ⟨g,u,hρ',hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (singularHull_compact (n+1)).isClosed hno'
  let g' : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ →ₗ[ℝ] ℝ :=
    g.toLinearMap - u • traceReLinear
  have hg (X : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ) :
      g' X = g X - u*X.trace.re := rfl
  obtain ⟨W,hW,hW'⟩ := real_linear_hermitian g'
  refine ⟨W,hW,?_ ,fun v hv hdet => ?_⟩
  · rw [hW' _ hρ, hg, ht, mul_one]
    exact sub_neg.mpr hρ'
  · let w := normalizeKet v
    have hu : w ∈ singularKets (n+1) := normalizeKet_singular hv hdet
    have hp : ketProjector w ∈ singularProjectors (n+1) := ⟨w,hu,rfl⟩
    have hh := hsep _ (subset_convexHull ℝ _ hp)
    have ht' : (ketProjector w).trace.re = 1 := by rw [ketProjector_trace, Complex.ofReal_re, hu.1]
    have hpos : 0 < g' (ketProjector w) := by
      rw [hg, ht', mul_one]
      exact sub_pos.mpr hh
    rw [hW' _ (ketProjector_isHermitian _), ← ketProjector_normalized hv, map_smul, smul_eq_mul]
    exact mul_pos (mass_pos hv) hpos

end
end PPT.Concrete


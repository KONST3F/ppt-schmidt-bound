import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt

/-! Real square-matrix SVD, including zero singular values.
The normalized nonzero image columns are extended to a full orthonormal
basis; no invertibility assumption is needed. -/
namespace PPT.Low
open Matrix WithLp
open scoped InnerProductSpace

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev RMatrix (n : Type*) := Matrix n n ℝ

def OrthogonalReal (U : RMatrix n) : Prop := Uᵀ*U=1 ∧ U*Uᵀ=1

private def frameMatrix (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) : RMatrix n :=
  (EuclideanSpace.basisFun n ℝ).toBasis.toMatrix b

omit [DecidableEq n] in
private theorem frameMatrix_entry (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (i j : n) :
    frameMatrix b i j = b j i := by
  rw [frameMatrix, Module.Basis.toMatrix_apply]
  exact EuclideanSpace.basisFun_repr ..

private theorem frameMatrix_orthogonal (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) :
    OrthogonalReal (frameMatrix b) := by
  unfold OrthogonalReal frameMatrix
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ⟨OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self ..,
    OrthonormalBasis.toMatrix_orthonormalBasis_self_mul_conjTranspose ..⟩

set_option maxHeartbeats 650000 in
/-- Without arbitrary rank assumptions, there are two orthogonal frames
in which the real matrix is diagonal. -/
theorem real_svd (C : RMatrix n) : ∃ L R : RMatrix n, OrthogonalReal L ∧ OrthogonalReal R ∧
    ∃ d : n → ℝ, Lᵀ*C*R=diagonal d := by
  classical
  let H := Cᴴ*C
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self C
  let V := hH.eigenvectorBasis
  let R := frameMatrix V
  let Y := C*R
  have hY : Yᴴ*Y = diagonal (fun i => (hH.eigenvalues i)) := by
    have E := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at E
    change Rᴴ * H * R = _ at E
    calc
      Yᴴ*Y = Rᴴ*H*R := by simp [Y,H,Matrix.mul_assoc]
      _ = diagonal (fun i => (hH.eigenvalues i)) := E
  let W : n → EuclideanSpace ℝ n := fun i => toLp 2 (Yᵀ i)
  have orth (i j : n) (hij : i≠j) : inner ℝ (W i) (W j) = 0 := by
    rw [show inner ℝ (W i) (W j) = (Yᴴ*Y) i j from inner_matrix_col_col Y Y i j,
      hY, Matrix.diagonal_apply_ne _ hij]
  let S : Set n := {i | W i ≠ 0}
  let Wn : n → EuclideanSpace ℝ n := fun i => (‖W i‖⁻¹ : ℝ) • W i
  have hN : Orthonormal ℝ (S.domRestrict Wn) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    change inner ℝ (Wn i) (Wn j) = if (Subtype.mk i hi : S)=Subtype.mk j hj then 1 else 0
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl]
      have hn : ‖W i‖ ≠ 0 := norm_ne_zero_iff.mpr hi
      rw [real_inner_self_eq_norm_sq]
      have hn' : 0 ≤ ‖W i‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      change ‖(‖W i‖⁻¹ : ℝ) • W i‖^2 = 1
      rw [norm_smul_of_nonneg hn',inv_mul_cancel₀ hn,one_pow]
    · rw [ite_eq_right (fun ev => h (congrArg Subtype.val ev))]
      simp only [Wn, real_inner_smul_left, real_inner_smul_right, orth i j h,mul_zero]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  obtain ⟨U,hU⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (v := Wn) (s := S) hcard hN
  let L := frameMatrix U
  let d := fun i => ‖W i‖
  have hcol (i : n) : W i = (d i) • U i := by
    by_cases h : W i=0
    · simp [d,h]
    · have h' : i ∈ S := h
      rw [hU i h']
      change W i = d i • ((‖W i‖⁻¹ : ℝ) • W i)
      rw [smul_smul]
      rw [show d i * ‖W i‖⁻¹ = 1 from mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  have hCD : C*R = L * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (C*R) i j = frameMatrix U i j * d j
    rw [frameMatrix_entry]
    have w := congrArg (fun (x : EuclideanSpace ℝ n) => x i) (hcol j)
    change (C*R) i j = d j * U j i at w
    exact w.trans (mul_comm _ _)
  have hL := frameMatrix_orthogonal U
  refine ⟨L,R,hL,frameMatrix_orthogonal V,d,?_⟩
  rw [Matrix.mul_assoc,hCD,← Matrix.mul_assoc,hL.1,one_mul]

end
end PPT.Low

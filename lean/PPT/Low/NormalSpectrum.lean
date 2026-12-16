import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import PPT.Concrete.Matrices

namespace PPT.Low.NormalSpectrum
open scoped ComplexConjugate
open Module End
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem adjoint_eigen (T : E →L[ℂ] E) (hT : IsStarNormal T)
    {v : E} {μ : ℂ} (hv : T v = μ • v) : T.adjoint v = conj μ • v := by
  let : IsStarNormal T := hT
  let Z : E →L[ℂ] E := μ • 1
  have hc : Commute T (star Z) := by
    change Commute T (star (μ • (1 : E →L[ℂ] E)))
    rw [star_smul,star_one]
    exact (Commute.one_right T).smul_right _
  have hN : IsStarNormal (T - Z) := hc.isStarNormal_sub
  have hZ : (T - Z) v = 0 := by
    change T v - μ • v = 0
    rw [hv,sub_self]
  have h := (ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff hN v).mpr hZ
  rw [← ContinuousLinearMap.star_eq_adjoint,star_sub] at h
  change (star T) v - (star Z) v = 0 at h
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  change T.adjoint v - (star (μ • (1 : E →L[ℂ] E))) v = 0 at h
  rw [star_smul,star_one] at h
  exact sub_eq_zero.mp h

theorem orthogonalFamily_eigenspaces (T : E →L[ℂ] E) (hT : IsStarNormal T) :
    OrthogonalFamily ℂ (fun μ : ℂ => eigenspace T.toLinearMap μ)
      (fun μ => (eigenspace T.toLinearMap μ).subtypeₗᵢ) := by
  rintro μ ν hμν ⟨v,hv⟩ ⟨w,hw⟩
  have hv : T v = μ • v := mem_eigenspace_iff.mp hv
  have hw : T w = ν • w := mem_eigenspace_iff.mp hw
  change inner ℂ v w = 0
  have h := ContinuousLinearMap.adjoint_inner_left T w v
  rw [adjoint_eigen T hT hv,hw,inner_smul_left,inner_smul_right] at h
  rw [Complex.conj_conj] at h
  exact (mul_eq_zero.mp (by linear_combination h : (μ-ν)*inner ℂ v w=0)).resolve_left
    (sub_ne_zero.mpr hμν)

theorem orthogonal_eigen_invariant (T : E →L[ℂ] E) (hT : IsStarNormal T)
    (μ : ℂ) (v : E) (hv : v ∈ (eigenspace T.toLinearMap μ)ᗮ) :
    T v ∈ (eigenspace T.toLinearMap μ)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  have hw' : T w = μ • w := mem_eigenspace_iff.mp hw
  rw [← ContinuousLinearMap.adjoint_inner_left T, adjoint_eigen T hT hw', inner_smul_left,
    (Submodule.mem_orthogonal _ _).mp hv w hw, mul_zero]

variable [hFinite : FiniteDimensional ℂ E]

include hFinite in
theorem orthogonal_eigenspaces_bot (T : E →L[ℂ] E) (hT : IsStarNormal T) :
    (⨆ μ, eigenspace T.toLinearMap μ)ᗮ = ⊥ := by
  let S := (⨆ μ, eigenspace T.toLinearMap μ)ᗮ
  have hS (v : E) (hv : v ∈ S) : T.toLinearMap v ∈ S := by
    dsimp only [S] at hv ⊢
    rw [← Submodule.iInf_orthogonal] at hv ⊢
    exact (Submodule.mem_iInf _).mpr (fun μ =>
      orthogonal_eigen_invariant T hT μ v ((Submodule.mem_iInf _).mp hv μ))
  rcases subsingleton_or_nontrivial S with h | h
  · exact Submodule.eq_bot_of_subsingleton
  have : Nontrivial S := h
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue (T.toLinearMap.restrict hS)
  have hc : Disjoint (eigenspace T.toLinearMap μ) S :=
    ((Submodule.isOrtho_orthogonal_right (⨆ μ, eigenspace T.toLinearMap μ)).mono_left
      (le_iSup _ μ)).disjoint
  exact False.elim ((Module.End.hasEigenvalue_iff.mp hμ)
    (Module.End.eigenspace_restrict_eq_bot hS hc))

include hFinite in
theorem normal_orthonormal_eigenbasis (T : E →L[ℂ] E) (hT : IsStarNormal T)
    {n : Nat} (hn : Module.finrank ℂ E = n) :
    ∃ (V : OrthonormalBasis (Fin n) ℂ E) (eigen : Fin n → ℂ),
      ∀ i, T (V i) = eigen i • V i := by
  classical
  have h := (orthogonalFamily_eigenspaces T hT).comp (f := fun μ : Eigenvalues T.toLinearMap => μ.val)
    Subtype.coe_injective
  have hi : DirectSum.IsInternal (fun μ : Eigenvalues T.toLinearMap => eigenspace T.toLinearMap μ) :=
    h.isInternal_iff.mpr (by
      change (⨆ μ : { μ // eigenspace T.toLinearMap μ ≠ ⊥ },
        eigenspace T.toLinearMap μ.val)ᗮ = ⊥
      rw [iSup_ne_bot_subtype,orthogonal_eigenspaces_bot T hT])
  refine ⟨hi.subordinateOrthonormalBasis hn h, fun i => (hi.subordinateOrthonormalBasisIndex hn i h).val,?_⟩
  intro i
  exact mem_eigenspace_iff.mp (hi.subordinateOrthonormalBasis_subordinate hn i h)

open Matrix

def projAtom {ι : Type*} (x : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec x.ofLp (star x.ofLp)

theorem projAtom_lin {ι : Type*} [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℂ ι) :
    (projAtom x).toEuclideanLin = (InnerProductSpace.rankOne ℂ x x).toLinearMap := by
  rw [projAtom, ← InnerProductSpace.symm_toEuclideanLin_rankOne]
  exact LinearEquiv.apply_symm_apply _ _

theorem eigenbasis_matrix_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Nat}
    (T : Matrix ι ι ℂ) (V : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ ι))
    (eigen : Fin n → ℂ) (hV : ∀ i, T.toEuclideanLin (V i) = eigen i • V i) :
    (∑ i, eigen i • projAtom (V i)) = T := by
  classical
  apply Matrix.toEuclideanLin.injective
  apply V.toBasis.ext
  intro i
  change Matrix.toEuclideanLin (∑ j, eigen j • projAtom (V j)) (V i) = T.toEuclideanLin (V i)
  rw [map_sum, LinearMap.sum_apply, hV]
  simp_rw [map_smul, LinearMap.smul_apply, projAtom_lin, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp V.orthonormal]
  simp

theorem normal_matrix_expansions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (hT : Tᴴ*T = T*Tᴴ) :
    ∃ (V : Fin (Fintype.card ι) → EuclideanSpace ℂ ι) (eigen : Fin (Fintype.card ι) → ℂ),
      (∑ i, projAtom (V i)) = 1 ∧
      (∑ i, eigen i • projAtom (V i)) = T ∧
      (∑ i, conj (eigen i) • projAtom (V i)) = Tᴴ ∧
      (∑ i, (eigen i * conj (eigen i)) • projAtom (V i)) = T*Tᴴ := by
  classical
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := T.toEuclideanLin.toContinuousLinearMap
  have hL : IsStarNormal L := by
    rw [isStarNormal_iff,Commute,SemiconjBy,ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.coe_injective
    simp only [ContinuousLinearMap.toLinearMap_mul]
    change T.toEuclideanLin.adjoint * T.toEuclideanLin =
      T.toEuclideanLin * T.toEuclideanLin.adjoint
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change Tᴴ.toEuclideanLin ∘ₗ T.toEuclideanLin =
      T.toEuclideanLin ∘ₗ Tᴴ.toEuclideanLin
    rw [← Matrix.toLpLin_mul 2 2 2, ← Matrix.toLpLin_mul 2 2 2, hT]
  obtain ⟨V,eigen,hV⟩ := normal_orthonormal_eigenbasis L hL finrank_euclideanSpace
  have hVe (i : Fin (Fintype.card ι)) : T.toEuclideanLin (V i) = eigen i • V i := hV i
  have hVa (i : Fin (Fintype.card ι)) : Tᴴ.toEuclideanLin (V i) = conj (eigen i) • V i := by
    have hh := adjoint_eigen L hL (hV i)
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact hh
  refine ⟨V,eigen,?_,eigenbasis_matrix_sum T V eigen hVe,
    eigenbasis_matrix_sum Tᴴ V (fun i => conj (eigen i)) hVa,?_⟩
  · have hb := eigenbasis_matrix_sum (1 : Matrix ι ι ℂ) V (fun _ => 1) (by
      intro i
      rw [Matrix.toLpLin_one]
      simp)
    simpa only [one_smul] using hb
  · apply eigenbasis_matrix_sum _ V _
    intro i
    rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, show
      (Matrix.toLpLin 2 2) Tᴴ (V i) = conj (eigen i) • V i from hVa i]
    rw [map_smul]
    change conj (eigen i) • T.toEuclideanLin (V i) = _
    rw [hVe,smul_smul,mul_comm]

def qubitForm {ι : Type*} (A B C : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  fun i j =>
    if i.1 = 0 then
      if j.1 = 0 then A i.2 j.2 else Bᴴ i.2 j.2
    else
      if j.1 = 0 then B i.2 j.2 else C i.2 j.2

theorem qubitForm_sep_from_normal_compression
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (T : Matrix κ κ ℂ) (hT : Tᴴ*T = T*Tᴴ)
    (e : ι → κ) (he : Function.Injective e) :
    PPT.Concrete.SchmidtNumberLE 1 (qubitForm 1 (T.submatrix e e) ((T*Tᴴ).submatrix e e)) := by
  classical
  obtain ⟨V,eigen,hI,hA,hB,hC⟩ := normal_matrix_expansions T hT
  let f : Fin 2 → Fin (Fintype.card κ) → ℂ := fun i k => if i = 0 then 1 else eigen k
  let X : (Fin 2 × ι) → Fin (Fintype.card κ) → ℂ :=
    fun p k => f p.1 k * (V k).ofLp (e p.2)
  refine ⟨Fin (Fintype.card κ), PPT.Concrete.frameOfFintype _, X, ?_, ?_⟩
  · intro i j
    rw [PPT.Concrete.ip_fintype]
    symm
    change qubitForm 1 (T.submatrix e e) ((T*Tᴴ).submatrix e e) i j =
      ∑ k, X i k * star (X j k)
    have hI' := congrArg (fun M : Matrix κ κ ℂ => M (e i.2) (e j.2)) hI
    have hA' := congrArg (fun M : Matrix κ κ ℂ => M (e i.2) (e j.2)) hA
    have hB' := congrArg (fun M : Matrix κ κ ℂ => M (e i.2) (e j.2)) hB
    have hC' := congrArg (fun M : Matrix κ κ ℂ => M (e i.2) (e j.2)) hC
    simp only [Matrix.sum_apply,Matrix.smul_apply,projAtom,Matrix.vecMulVec_apply,Pi.star_apply,
      Complex.star_def, smul_eq_mul] at hI' hA' hB' hC'
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · simpa only [X,f,hi,hj,ite_true,one_mul,qubitForm,Matrix.one_apply,he.eq_iff,
        Complex.star_def] using hI'.symm
    · simp only [X,f,hi,hj,ite_true,ite_false,one_mul,qubitForm,Matrix.conjTranspose_apply,
        Matrix.submatrix_apply,Complex.star_def,map_mul]
      simp only [Matrix.conjTranspose_apply,Complex.star_def] at hB'
      rw [← hB']
      apply Finset.sum_congr rfl
      intro k _
      ring
    · simp only [X,f,hi,hj,ite_true,ite_false,one_mul,qubitForm,Matrix.submatrix_apply,
        Complex.star_def]
      rw [← hA']
      apply Finset.sum_congr rfl
      intro k _
      ring
    · simp only [X,f,hi,hj,ite_false,qubitForm,Matrix.submatrix_apply,Complex.star_def,map_mul]
      rw [← hC']
      apply Finset.sum_congr rfl
      intro k _
      ring
  · intro k
    apply (PPT.Concrete.rankLE_iff_factor _).mpr
    refine ⟨fun i _ => f i k, fun _ j => (V k).ofLp (e j), ?_⟩
    ext i j
    change f i k * (V k).ofLp (e j) = ∑ _ : Fin 1, f i k * (V k).ofLp (e j)
    simp

end PPT.Low.NormalSpectrum

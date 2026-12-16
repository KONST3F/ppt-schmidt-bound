import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace PPT.Low.NormalCompletion
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem equalNorm_principal_phase {K : Submodule ℂ E} (hK : K.IsPrincipal)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hn : ‖x‖ = ‖y‖) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ x = ν • y := by
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := norm_eq_zero.mp (by simpa [hy0] using hn)
    exact ⟨1, norm_one, by simp [hx0, hy0]⟩
  · obtain ⟨v, hv⟩ := hK.principal
    have hxv := (Submodule.mem_span_singleton.mp (hv ▸ hx))
    have hyv := (Submodule.mem_span_singleton.mp (hv ▸ hy))
    obtain ⟨a, ha⟩ := hxv
    obtain ⟨b, hb⟩ := hyv
    have hv0 : v ≠ 0 := by
      intro hh
      apply hy0
      simpa [hh] using hb.symm
    have hb0 : b ≠ 0 := by
      intro hh
      apply hy0
      simpa [hh] using hb.symm
    have hh : ‖a‖ = ‖b‖ := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0)
      simpa only [← norm_smul, ha, hb] using hn
    refine ⟨a / b, ?_, ?_⟩
    · rw [norm_div, hh, div_self (norm_ne_zero_iff.mpr hb0)]
    · rw [← ha, ← hb, smul_smul, div_mul_cancel₀ a hb0]

theorem real_dominant_twisted_zero {r : ℝ} {c t : ℂ}
    (hc : ‖c‖ < r) (h : (r : ℂ) * t + c * conj t = 0) : t = 0 := by
  have hr : 0 ≤ r := le_trans (norm_nonneg _) hc.le
  have h' : (r : ℂ) * t = -(c * conj t) := eq_neg_of_add_eq_zero_left h
  have h'' := congrArg (fun z : ℂ => ‖z‖) h'
  simp only [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h''
  by_contra ht
  exact (ne_of_lt (mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr ht))) h''.symm

variable [hFinite : FiniteDimensional ℂ E]

theorem gram_swapped_phase {x y a b : E} (hxy : inner ℂ x x = inner ℂ y y)
    (hab : ‖a‖ = ‖b‖) (hk : inner ℂ y b = conj (inner ℂ x a))
    (hh : inner ℂ x b = conj (inner ℂ y a))
    (hd : Module.finrank ℂ ((Submodule.span ℂ {x, y})ᗮ : Submodule ℂ E) ≤ 1) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ ν • b - a ∈ Submodule.span ℂ {x, y} := by
  let K := Submodule.span ℂ ({x, y} : Set E)
  have hx : x ∈ K := Submodule.subset_span (by simp)
  have hy : y ∈ K := Submodule.subset_span (by simp)
  have haK : K.starProjection a ∈ K := (K.orthogonalProjectionOnto a).property
  obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp haK
  let c : E := p • x + q • y
  let d : E := conj q • x + conj p • y
  have hc : c ∈ K := K.add_mem (K.smul_mem p hx) (K.smul_mem q hy)
  have hd' : d ∈ K := K.add_mem (K.smul_mem _ hx) (K.smul_mem _ hy)
  have haO : a - c ∈ Kᗮ := by
    change a - (p • x + q • y) ∈ Kᗮ
    rw [hpq]
    exact K.sub_starProjection_mem_orthogonal a
  have hax : inner ℂ x a = inner ℂ x c := by
    have := (K.mem_orthogonal (a-c)).mp haO x hx
    rw [inner_sub_right] at this
    exact sub_eq_zero.mp this
  have hay : inner ℂ y a = inner ℂ y c := by
    have := (K.mem_orthogonal (a-c)).mp haO y hy
    rw [inner_sub_right] at this
    exact sub_eq_zero.mp this
  have hbx : inner ℂ x b = inner ℂ x d := by
    rw [hh, hay]
    simp only [c, d, inner_add_right, inner_smul_right, map_add, map_mul, inner_conj_symm, hxy]
    ring
  have hby : inner ℂ y b = inner ℂ y d := by
    rw [hk, hax]
    simp only [c, d, inner_add_right, inner_smul_right, map_add, map_mul, inner_conj_symm, hxy]
    ring
  have hbO : b - d ∈ Kᗮ := by
    apply (K.mem_orthogonal _).mpr
    intro w hw
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hw
    simp only [inner_add_left, inner_smul_left, inner_sub_right, hbx, hby, sub_self]
  have hcd₁ : inner ℂ c c = inner ℂ d d := by
    simp only [c, d, inner_add_right, inner_add_left, inner_smul_left, inner_smul_right, hxy,
      Complex.conj_conj]
    ring
  have hcd : ‖c‖ ^ 2 = ‖d‖ ^ 2 := by
    simpa only [inner_self_eq_norm_sq] using congrArg (RCLike.re (K := ℂ)) hcd₁
  have ha' : inner ℂ c (a-c) = 0 := (K.mem_orthogonal _).mp haO _ hc
  have hb' : inner ℂ d (b-d) = 0 := (K.mem_orthogonal _).mp hbO _ hd'
  have haN := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero c (a-c) ha'
  have hbN := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero d (b-d) hb'
  have hac : c + (a - c) = a := by abel
  have hbd : d + (b - d) = b := by abel
  rw [hac] at haN
  rw [hbd] at hbN
  have hp : ‖a-c‖ = ‖b-d‖ := by
    have hpp : ‖a-c‖ ^ 2 = ‖b-d‖ ^ 2 := by grind
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hpp
  obtain ⟨ν, hν, hph⟩ := equalNorm_principal_phase
    ((Submodule.finrank_le_one_iff_isPrincipal _).mp hd) haO hbO hp
  refine ⟨ν, hν, ?_⟩
  have hEq : ν • b - a = ν • d - c := by
    rw [smul_sub] at hph
    abel_nf at hph ⊢
    grind
  rw [hEq]
  exact K.sub_mem (K.smul_mem ν hd') hc

omit [FiniteDimensional ℂ E] in
theorem residual_form {x y t : E} (hxy : ‖x‖ = ‖y‖)
    (hcs : ‖inner ℂ x y‖ < ‖x‖ ^ 2)
    (ht : t ∈ Submodule.span ℂ {x,y})
    (hg : inner ℂ x t = -conj (inner ℂ y t)) :
    ∃ z : ℂ, t = conj z • x - z • y := by
  obtain ⟨p,q,rfl⟩ := Submodule.mem_span_pair.mp ht
  simp only [inner_add_right, inner_smul_right, map_add, map_mul, inner_conj_symm] at hg
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hxy] at hg
  have hh : ((‖x‖ ^ 2 : ℝ) : ℂ) * (p + conj q) +
      (inner ℂ x y) * conj (p + conj q) = 0 := by
    rw [hxy]
    rw [Complex.ofReal_pow]
    simp only [map_add, Complex.conj_conj] at *
    linear_combination hg
  have hq : p = -conj q := eq_neg_of_add_eq_zero_left (real_dominant_twisted_zero hcs hh)
  refine ⟨-q, ?_⟩
  simp [hq]

theorem normal_completion_exists_data {x y a b : E} (hxy : ‖x‖ = ‖y‖)
    (hcs : ‖inner ℂ x y‖ < ‖x‖ ^ 2)
    (hab : ‖a‖ = ‖b‖) (hk : inner ℂ y b = conj (inner ℂ x a))
    (hh : inner ℂ x b = conj (inner ℂ y a))
    (hd : Module.finrank ℂ ((Submodule.span ℂ {x, y})ᗮ : Submodule ℂ E) ≤ 1) :
    ∃ ν z : ℂ, ‖ν‖ = 1 ∧ ν • b - a = conj z • (ν • x) - z • y := by
  have hxy' : inner ℂ x x = inner ℂ y y := by
    simp only [inner_self_eq_norm_sq_to_K, hxy]
  obtain ⟨ν,hν,hmem⟩ := gram_swapped_phase hxy' hab hk hh hd
  have hspan : Submodule.span ℂ ({x,y} : Set E) = Submodule.span ℂ ({ν • x,y} : Set E) := by
    have hν0 : ν ≠ 0 := by intro hh; simp [hh] at hν
    apply le_antisymm
    · rw [Submodule.span_le, Set.pair_subset_iff]
      refine ⟨?_, Submodule.subset_span (by simp)⟩
      have hh := (Submodule.span ℂ ({ν • x,y} : Set E)).smul_mem (ν⁻¹)
        (Submodule.subset_span (by simp : ν • x ∈ ({ν • x,y} : Set E)))
      change x ∈ Submodule.span ℂ ({ν • x,y} : Set E)
      simpa only [smul_smul, inv_mul_cancel₀ hν0, one_smul] using hh
    · rw [Submodule.span_le, Set.pair_subset_iff]
      exact ⟨(Submodule.span ℂ ({x,y} : Set E)).smul_mem ν (Submodule.subset_span (by simp)),
        Submodule.subset_span (by simp)⟩
  have hn : ‖ν • x‖ = ‖x‖ := by rw [norm_smul,hν,one_mul]
  have hcs' : ‖inner ℂ (ν • x) y‖ < ‖ν • x‖ ^ 2 := by
    simpa only [inner_smul_left, norm_mul, Complex.norm_conj, hν, one_mul, hn] using hcs
  have hν1 : conj ν * ν = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hν]
    norm_num
  have hg : inner ℂ (ν • x) (ν • b - a) = -conj (inner ℂ y (ν • b - a)) := by
    simp only [inner_sub_right, inner_smul_right, inner_smul_left, hk, hh, map_sub, map_mul,
      Complex.conj_conj] at *
    linear_combination (conj (inner ℂ y a)) * hν1
  obtain ⟨z,hz⟩ := residual_form (hn.trans hxy) hcs' (hspan ▸ hmem) hg
  exact ⟨ν,z,hν,hz⟩

include hFinite in
theorem normal_completion_exists_data_of_finrank_le_three {x y a b : E}
    (hxy : ‖x‖ = ‖y‖) (hy0 : y ≠ 0) (hind : ∀ t : ℂ, t • y ≠ x)
    (hab : ‖a‖ = ‖b‖) (hk : inner ℂ y b = conj (inner ℂ x a))
    (hh : inner ℂ x b = conj (inner ℂ y a)) (hi : Module.finrank ℂ E ≤ 3) :
    ∃ ν z : ℂ, ‖ν‖ = 1 ∧ ν • b - a = conj z • (ν • x) - z • y := by
  let v : Fin 2 → E := fun i => if i = 0 then x else y
  have hv : LinearIndependent ℂ v := linearIndependent_fin2.mpr (by simpa [v] using And.intro hy0 hind)
  have hspan : Set.range v = ({x,y} : Set E) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [v]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0,by simp [v]⟩
      · exact ⟨1,by simp [v]⟩
  have hd : Module.finrank ℂ ((Submodule.span ℂ {x,y})ᗮ : Submodule ℂ E) ≤ 1 := by
    have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({x,y} : Set E))
    have h2 : Module.finrank ℂ (Submodule.span ℂ ({x,y} : Set E)) = 2 := by
      rw [← hspan, finrank_span_eq_card hv]
      rfl
    omega
  have hx0 : x ≠ 0 := by intro hx; exact hind 0 (by simp [hx])
  have hcs : ‖inner ℂ x y‖ < ‖x‖ ^ 2 := by
    rw [sq, hxy]
    have hc := norm_inner_le_norm (𝕜 := ℂ) x y
    rw [hxy] at hc
    exact lt_of_le_of_ne hc (fun H => by
      obtain ⟨r,hr,h⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) hx0 hy0).mp (by rwa [hxy])
      exact hind r⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ hr, one_smul]))
  exact normal_completion_exists_data hxy hcs hab hk hh hd

open Matrix in
def outer {ι : Type*} (x : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec x.ofLp (star x.ofLp)

open Matrix in
theorem trace_mul_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (B * outer x).trace = inner ℂ x (B.toEuclideanLin x) := by
  rw [outer, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.toLpLin_apply, PiLp.inner_apply]
  simp [dotProduct, RCLike.inner_apply]

open Matrix in
theorem trace_outer {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    (outer x).trace = inner ℂ x x := by
  rw [outer, Matrix.trace_vecMulVec, PiLp.inner_apply]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, RCLike.inner_apply]

open Matrix in
theorem trace_outer_mul_outer_self {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    (outer x * outer x).trace = (outer x).trace ^ 2 := by
  rw [outer, Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec]
  simp only [op_smul_eq_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm
    (star x.ofLp) x.ofLp, sq]

open Matrix in
theorem completion_trace_identities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι)
    (hD : Bᴴ * B - B * Bᴴ = outer x - outer y) :
    ‖x‖ = ‖y‖ ∧
    ‖B.toEuclideanLin y‖ = ‖Bᴴ.toEuclideanLin x‖ ∧
    inner ℂ y (Bᴴ.toEuclideanLin x) = conj (inner ℂ x (B.toEuclideanLin y)) ∧
    inner ℂ x (Bᴴ.toEuclideanLin x) = conj (inner ℂ y (B.toEuclideanLin y)) := by
  let N := Bᴴ * B
  let M := B * Bᴴ
  let U := outer x
  let V := outer y
  change N - M = U - V at hD
  have ht := congrArg Matrix.trace hD
  change (N - M).trace = (U - V).trace at ht
  simp only [Matrix.trace_sub] at ht
  have hNM : N.trace = M.trace := Matrix.trace_mul_comm _ _
  have hUV : U.trace = V.trace := by linear_combination hNM - ht
  have hUU : (U*U).trace = (V*V).trace := by
    change (outer x * outer x).trace = (outer y * outer y).trace
    rw [trace_outer_mul_outer_self, trace_outer_mul_outer_self, hUV]
  have hNN : (N*N).trace = (M*M).trace := by
    dsimp [N,M]
    rw [← Matrix.mul_assoc (Bᴴ * B) Bᴴ B, Matrix.trace_mul_comm _ B,
      ← Matrix.mul_assoc (B * Bᴴ) B Bᴴ]
    simp only [Matrix.mul_assoc]
  have hb : (B*N).trace = (B*M).trace := by
    dsimp [N,M]
    simp only [← Matrix.mul_assoc]
    exact Matrix.trace_mul_cycle B Bᴴ B
  have hb' : (B*U).trace = (B*V).trace := by
    have hh := congrArg (fun T : Matrix ι ι ℂ => (B * T).trace) hD
    simp only [Matrix.mul_sub,Matrix.trace_sub] at hh
    linear_combination hb - hh
  have hm : ((N-M)*(N+M)).trace = 0 := by
    simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.trace_sub,Matrix.trace_add]
    rw [Matrix.trace_mul_comm M N, hNN]
    ring
  have ha : ((U-V)*(U+V)).trace = 0 := by
    simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.trace_sub,Matrix.trace_add]
    rw [Matrix.trace_mul_comm V U, hUU]
    ring
  have hm' : ((N+M)*(U-V)).trace = 0 := by
    rw [← hD, Matrix.trace_mul_comm, hm]
  have ha' : ((N-M)*(U+V)).trace = 0 := by rwa [hD]
  simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_add] at hm'
  simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.trace_sub,Matrix.trace_add] at ha'
  have hab : (N*V).trace = (M*U).trace := by
    linear_combination (1/2 : ℂ) * ha' - (1/2 : ℂ) * hm'
  have aEq : (N*V).trace = inner ℂ (B.toEuclideanLin y) (B.toEuclideanLin y) := by
    dsimp [N,V]
    rw [trace_mul_outer,Matrix.toLpLin_mul 2 2 2,LinearMap.comp_apply]
    change inner ℂ y (Bᴴ.toEuclideanLin (B.toEuclideanLin y)) = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have bEq : (M*U).trace = inner ℂ (Bᴴ.toEuclideanLin x) (Bᴴ.toEuclideanLin x) := by
    dsimp [M,U]
    rw [trace_mul_outer,Matrix.toLpLin_mul 2 2 2,LinearMap.comp_apply]
    change inner ℂ x (B.toEuclideanLin (Bᴴ.toEuclideanLin x)) = _
    have hadj' := Matrix.toEuclideanLin_conjTranspose_eq_adjoint Bᴴ
    rw [Matrix.conjTranspose_conjTranspose] at hadj'
    rw [hadj', LinearMap.adjoint_inner_right]
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
  have hBxy : inner ℂ x (B.toEuclideanLin x) = inner ℂ y (B.toEuclideanLin y) := by
    change (B*outer x).trace = (B*outer y).trace at hb'
    simpa only [trace_mul_outer] using hb'
  refine ⟨?_,?_,?_,?_⟩
  · change (outer x).trace = (outer y).trace at hUV
    rw [trace_outer,trace_outer] at hUV
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [inner_self_eq_norm_sq] using congrArg (RCLike.re (K:=ℂ)) hUV
  · rw [aEq,bEq] at hab
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [inner_self_eq_norm_sq] using congrArg (RCLike.re (K:=ℂ)) hab
  · rw [hadj, LinearMap.adjoint_inner_right, inner_conj_symm]
  · rw [hadj, LinearMap.adjoint_inner_right, ← hBxy, inner_conj_symm]

open Matrix
def column {ι : Type*} (x : EuclideanSpace ℂ ι) : Matrix ι Unit ℂ :=
  fun i _ => x.ofLp i

def corner (z : ℂ) : Matrix Unit Unit ℂ := fun _ _ => z

theorem col_mul_colH {ι : Type*} (x : EuclideanSpace ℂ ι) :
    column x * (column x)ᴴ = outer x := by
  ext i j
  simp [column,outer,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply]

theorem colH_mul_col {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    (column x)ᴴ * column x = corner (outer x).trace := by
  ext i j
  simp [column,corner,outer,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.trace_vecMulVec,
    dotProduct,mul_comm]

theorem outer_of_phase {ι : Type*} {ν : ℂ} (hν : ‖ν‖ = 1) (x : EuclideanSpace ℂ ι) :
    outer (ν • x) = outer x := by
  have hn : ν * conj ν = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hν]; norm_num
  ext i j
  change (ν * x.ofLp i) * conj (ν * x.ofLp j) = x.ofLp i * conj (x.ofLp j)
  rw [map_mul]
  calc
    (ν * x.ofLp i) * (conj ν * conj (x.ofLp j)) =
        (ν * conj ν) * (x.ofLp i * conj (x.ofLp j)) := by ring
    _ = _ := by rw [hn,one_mul]

theorem upperRight_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) (ν z : ℂ)
    (h : ν • (Bᴴ.toEuclideanLin x) - B.toEuclideanLin y = conj z • (ν • x) - z • y) :
    Bᴴ * column (ν • x) + column y * corner z =
    B * column y + column (ν • x) * (corner z)ᴴ := by
  ext i j
  have hh := congrArg (fun p : EuclideanSpace ℂ ι => p.ofLp i) h
  simp only [Matrix.toLpLin_apply] at hh
  change ν * (Bᴴ.mulVec x.ofLp) i - (B.mulVec y.ofLp) i =
    conj z * (ν * x.ofLp i) - z * y.ofLp i at hh
  simp only [Matrix.add_apply, column, corner, Matrix.mul_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.conjTranspose_apply, Fintype.sum_unique]
  change ((Bᴴ.mulVec (ν • x.ofLp)) i) + y.ofLp i * z =
      ((B.mulVec y.ofLp) i) + (ν * x.ofLp i) * conj z
  rw [Matrix.mulVec_smul]
  change ν * (Bᴴ.mulVec x.ofLp) i + y.ofLp i * z =
      (B.mulVec y.ofLp) i + (ν * x.ofLp i) * conj z
  linear_combination hh

theorem concrete_normal_border_three
    (B : Matrix (Fin 3) (Fin 3) ℂ) (x y : EuclideanSpace ℂ (Fin 3))
    (hD : Bᴴ * B - B * Bᴴ = outer x - outer y)
    (hy0 : y ≠ 0) (hind : ∀ t : ℂ, t • y ≠ x) :
    ∃ ν z : ℂ, ‖ν‖ = 1 ∧
      let S := Matrix.fromBlocks B (column (ν • x)) (column y)ᴴ (corner z)
      Sᴴ * S = S * Sᴴ ∧
      ((S * Sᴴ).submatrix Sum.inl Sum.inl) = B*Bᴴ + outer x := by
  obtain ⟨hxy,hab,hk,hh⟩ := completion_trace_identities B x y hD
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) ≤ 3 := by
    simp [finrank_euclideanSpace]
  obtain ⟨ν,z,hν,hz⟩ := normal_completion_exists_data_of_finrank_le_three hxy hy0 hind hab hk hh hdim
  have hur := upperRight_blocks B x y ν z hz
  have hul : Bᴴ * B + column y * (column y)ᴴ =
      B * Bᴴ + column (ν • x) * (column (ν • x))ᴴ := by
    rw [col_mul_colH,col_mul_colH,outer_of_phase hν]
    calc
      Bᴴ * B + outer y = (Bᴴ * B - B * Bᴴ) + (B * Bᴴ + outer y) := by abel
      _ = (outer x - outer y) + (B * Bᴴ + outer y) := by rw [hD]
      _ = B * Bᴴ + outer x := by abel
  have hbr : (column (ν • x))ᴴ * column (ν • x) + (corner z)ᴴ * corner z =
      (column y)ᴴ * column y + corner z * (corner z)ᴴ := by
    have htr : (outer (ν • x)).trace = (outer y).trace := by
      rw [outer_of_phase hν,trace_outer,trace_outer,inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K,hxy]
    rw [colH_mul_col,colH_mul_col,htr]
    ext i j
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,corner,mul_comm]
  have hll : (column (ν • x))ᴴ * B + (corner z)ᴴ * (column y)ᴴ =
      (column y)ᴴ * Bᴴ + corner z * (column (ν • x))ᴴ := by
    simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hur
  refine ⟨ν,z,hν,?_⟩
  dsimp only
  constructor
  · rw [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_conjTranspose,
      Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,hul,hur,hll,hbr]
  · rw [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_conjTranspose,
      Matrix.fromBlocks_multiply]
    change B * Bᴴ + column (ν • x) * (column (ν • x))ᴴ = B * Bᴴ + outer x
    rw [col_mul_colH, outer_of_phase hν]

end PPT.Low.NormalCompletion

import PPT.Low.NormalCompletion
import PPT.Low.NormalSpectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.PosDef

namespace PPT.Low.Normalized
open scoped ComplexConjugate BigOperators ComplexOrder
open Matrix PPT.Concrete
open PPT.Low.NormalSpectrum
open PPT.Low.NormalCompletion (outer outer_of_phase concrete_normal_border_three completion_trace_identities)

theorem schmidt_add {A B : Type} {r : Nat} {ρ σ : Matrix (A × B) (A × B) ℂ}
    (hρ : SchmidtNumberLE r ρ) (hσ : SchmidtNumberLE r σ) :
    SchmidtNumberLE r (ρ + σ) := by
  obtain ⟨I,F,X,hX,hRX⟩ := hρ
  obtain ⟨J,G,Y,hY,hRY⟩ := hσ
  refine ⟨I ⊕ J,F.sum G,fun p => Sum.elim (X p) (Y p), ?_, ?_⟩
  · intro i j
    rw [PPT.ip_sum]
    change PPT.ip F.items (X i) (X j) + PPT.ip G.items (Y i) (Y j) = ρ i j + σ i j
    rw [hX,hY]
  · intro t
    cases t with
    | inl t => exact hRX t
    | inr t => exact hRY t

theorem schmidt_product_atom {A B : Type} (a : A → ℂ) (b : B → ℂ) :
    SchmidtNumberLE 1 (Matrix.vecMulVec (fun i : A × B => a i.1 * b i.2)
      (star (fun i : A × B => a i.1 * b i.2))) := by
  let X : (A × B) → Unit → ℂ := fun i _ => a i.1 * b i.2
  refine ⟨Unit,frameOfFintype Unit,X,?_,?_⟩
  · intro i j
    rw [ip_fintype]
    simp [X,Matrix.vecMulVec_apply]
  · intro k
    apply (rankLE_iff_factor _).mpr
    refine ⟨fun i _ => a i,fun _ j => b j,?_⟩
    ext i j
    change a i * b j = ∑ _ : Fin 1, a i * b j
    simp

theorem qubitForm_tail_atom {ι : Type} (x : EuclideanSpace ℂ ι) :
    SchmidtNumberLE 1 (qubitForm 0 0 (outer x)) := by
  let a : Fin 2 → ℂ := fun i => if i = 0 then 0 else 1
  convert schmidt_product_atom a x.ofLp using 1
  ext i j
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
    simp [qubitForm,a,hi,hj,outer,Matrix.vecMulVec_apply]

theorem qubitForm_tail_add {ι : Type} (A B C D : Matrix ι ι ℂ) :
    qubitForm A B (C+D) = qubitForm A B C + qubitForm 0 0 D := by
  ext i j
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [qubitForm,hi,hj]

theorem qubitForm_sep_of_normal {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : Bᴴ*B = B*Bᴴ) :
    SchmidtNumberLE 1 (qubitForm 1 B (B*Bᴴ)) :=
  qubitForm_sep_from_normal_compression B hB id Function.injective_id

theorem normalized_rankOne_defects_three
    (B C : Matrix (Fin 3) (Fin 3) ℂ) (x y : EuclideanSpace ℂ (Fin 3))
    (hx : C - B*Bᴴ = outer x) (hy : C - Bᴴ*B = outer y) :
    SchmidtNumberLE 1 (qubitForm 1 B C) := by
  have hc : C = B*Bᴴ + outer x := by
    have hh := sub_eq_iff_eq_add.mp hx
    simpa [add_comm] using hh
  have hc' : C = Bᴴ*B + outer y := by
    have hh := sub_eq_iff_eq_add.mp hy
    simpa [add_comm] using hh
  have hD : Bᴴ*B - B*Bᴴ = outer x - outer y := by
    calc
      Bᴴ*B - B*Bᴴ = (C-outer y) - (C-outer x) := by rw [← hx,← hy]; abel
      _ = outer x - outer y := by abel
  have hxy := (completion_trace_identities B x y hD).1
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := norm_eq_zero.mp (by simpa [hy0] using hxy)
    have hB : Bᴴ*B = B*Bᴴ := sub_eq_zero.mp (by simpa [hx0,hy0,outer] using hD)
    rw [hc, hx0]
    change SchmidtNumberLE 1 (qubitForm 1 B (B*Bᴴ + outer (0 : EuclideanSpace ℂ (Fin 3))))
    rw [qubitForm_tail_add]
    exact schmidt_add (qubitForm_sep_of_normal B hB) (qubitForm_tail_atom 0)
  · by_cases hind : ∀ t : ℂ, t • y ≠ x
    · obtain ⟨ν,z,_,hN,hC⟩ := concrete_normal_border_three B x y hD hy0 hind
      let S := Matrix.fromBlocks B (PPT.Low.NormalCompletion.column (ν • x))
        (PPT.Low.NormalCompletion.column y)ᴴ (PPT.Low.NormalCompletion.corner z)
      have hs := qubitForm_sep_from_normal_compression S hN (Sum.inl : Fin 3 → Fin 3 ⊕ Unit)
        Sum.inl_injective
      rw [hC,← hc] at hs
      exact hs
    · push Not at hind
      obtain ⟨t,ht⟩ := hind
      have hh : ‖t‖ = 1 := by
        apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hy0)
        simpa [← norm_smul,ht] using hxy
      have hB : Bᴴ*B = B*Bᴴ := sub_eq_zero.mp (by rwa [← ht, outer_of_phase hh, sub_self] at hD)
      rw [hc,qubitForm_tail_add]
      exact schmidt_add (qubitForm_sep_of_normal B hB) (qubitForm_tail_atom x)

def sumQubitEquiv (ι : Type) : ι ⊕ ι ≃ Fin 2 × ι where
  toFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by rintro (a|a) <;> simp
  right_inv := by rintro ⟨i,a⟩; fin_cases i <;> simp

theorem qubitForm_sum {ι : Type} (A B C : Matrix ι ι ℂ) :
    (qubitForm A B C).submatrix (sumQubitEquiv ι) (sumQubitEquiv ι) =
      Matrix.fromBlocks A Bᴴ B C := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [qubitForm,Matrix.submatrix_apply,sumQubitEquiv]

theorem pt_qubitForm {ι : Type} (A B C : Matrix ι ι ℂ) :
    partialTranspose (qubitForm A B C) = qubitForm A Bᴴ C := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases i <;> fin_cases j <;> simp [partialTranspose,qubitForm]

theorem qubitForm_one_psd_iff {ι : Type} [Fintype ι] [DecidableEq ι] (B C : Matrix ι ι ℂ) :
    (qubitForm 1 B C).PosSemidef ↔ (C - B*Bᴴ).PosSemidef := by
  have : Invertible (1 : Matrix ι ι ℂ) := invertibleOne
  rw [← Matrix.posSemidef_submatrix_equiv (sumQubitEquiv ι),qubitForm_sum]
  have h := Matrix.PosDef.fromBlocks₁₁ (A := (1 : Matrix ι ι ℂ)) Bᴴ C Matrix.PosDef.one
  simpa only [Matrix.conjTranspose_conjTranspose,mul_one,← invOf_eq_nonsing_inv,invOf_one] using h

theorem diagSum_rank {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) :
    (Matrix.diagonal (Sum.elim (fun _ : ι => 1) f)).rank =
      Fintype.card ι + (Matrix.diagonal f).rank := by
  classical
  rw [Matrix.rank_diagonal,Matrix.rank_diagonal, ← Fintype.card_sum]
  apply Fintype.card_congr
  exact
    { toFun := by
        rintro ⟨i,h⟩
        rcases i with i|j
        · exact .inl i
        · exact .inr ⟨j,h⟩
      invFun := fun p => match p with
        | .inl i => ⟨.inl i, by simp⟩
        | .inr j => ⟨.inr j.val, j.property⟩
      left_inv := by rintro ⟨i,h⟩; cases i <;> rfl
      right_inv := by rintro (i|⟨j,h⟩) <;> rfl }

theorem block_diag_one_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : D.IsHermitian) :
    (Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 D).rank = Fintype.card ι + D.rank := by
  classical
  let f : ι → ℂ := fun i => (hD.eigenvalues i : ℂ)
  let W : Matrix ι ι ℂ := hD.eigenvectorUnitary
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 0 0 W
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 0 0 Wᴴ
  have hW : IsUnit W := Unitary.isUnit_coe
  have hWa : IsUnit Wᴴ := hW.star
  have hL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp
    (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,hW⟩)
  have hR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp
    (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,hWa⟩)
  have he : D = W * Matrix.diagonal f * Wᴴ := hD.spectral_theorem
  have hS : Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 D =
      L * Matrix.diagonal (Sum.elim (fun _ : ι => 1) f) * R := by
    have hh : Matrix.diagonal (Sum.elim (fun _ : ι => (1 : ℂ)) f) =
        Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 (Matrix.diagonal f) := by
      ext (i|i) (j|j) <;> simp [Matrix.diagonal_apply,Matrix.one_apply]
    rw [hh]
    simp only [L,R,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
      zero_add,mul_one,one_mul,← he]
  rw [hS,Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL,diagSum_rank]
  have hDr := congrArg Matrix.rank he
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hWa),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hW)] at hDr
  rw [hDr]

theorem qubitForm_one_rank {ι : Type} [Fintype ι] [DecidableEq ι] (B C : Matrix ι ι ℂ)
    (hC : C.IsHermitian) :
    (qubitForm 1 B C).rank = Fintype.card ι + (C-B*Bᴴ).rank := by
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 0 B 1
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks 1 Bᴴ 0 1
  have hL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp
    (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,isUnit_one⟩)
  have hR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp
    (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one,isUnit_one⟩)
  have : Invertible (1 : Matrix ι ι ℂ) := invertibleOne
  have hF : Matrix.fromBlocks (1 : Matrix ι ι ℂ) Bᴴ B C =
      L * Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 (C-B*Bᴴ) * R := by
    simpa only [L,R,invOf_one,mul_one,one_mul] using
      Matrix.fromBlocks_eq_of_invertible₁₁ (1 : Matrix ι ι ℂ) Bᴴ B C
  have h := Matrix.rank_submatrix (qubitForm 1 B C) (sumQubitEquiv ι) (sumQubitEquiv ι)
  rw [qubitForm_sum,hF,Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL] at h
  rw [← h,block_diag_one_rank _ (hC.sub (Matrix.isHermitian_mul_conjTranspose_self _))]

theorem hermitian_zero_of_rank_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : D.IsHermitian) (hr : D.rank = 0) : D = 0 := by
  classical
  have hh : Fintype.card {i // hD.eigenvalues i ≠ 0} = 0 :=
    hD.rank_eq_card_non_zero_eigs.symm.trans hr
  have he (i : ι) : hD.eigenvalues i = 0 := by
    by_contra ht
    exact (Fintype.card_eq_zero_iff.mp hh).false ⟨i,ht⟩
  rw [hD.spectral_theorem]
  simp [Function.comp_def,he]

theorem psd_rank_le_one_outer {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : D.PosSemidef) (hr : D.rank ≤ 1) :
    ∃ x : EuclideanSpace ℂ ι, D = outer x := by
  classical
  let hH := hD.isHermitian
  by_cases hh : ∃ k, hH.eigenvalues k ≠ 0
  · obtain ⟨k,hk⟩ := hh
    have hc : Fintype.card {i // hH.eigenvalues i ≠ 0} ≤ 1 :=
      hH.rank_eq_card_non_zero_eigs ▸ hr
    let hSub := Fintype.card_le_one_iff_subsingleton.mp hc
    have he (i : ι) (hi : i ≠ k) : hH.eigenvalues i = 0 := by
      by_contra ht
      exact hi (congrArg Subtype.val (hSub.elim ⟨i,ht⟩ ⟨k,hk⟩))
    let t := Real.sqrt (hH.eigenvalues k)
    refine ⟨(t : ℂ) • hH.eigenvectorBasis k, ?_⟩
    conv_lhs => rw [hH.spectral_theorem,Unitary.conjStarAlgAut_apply]
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single k]
    · simp only [Matrix.mul_diagonal, Function.comp_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def, outer,
        Matrix.vecMulVec_apply, Pi.star_apply, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
      have ht : (t : ℂ) * t = RCLike.ofReal (K := ℂ) (hH.eigenvalues k) := by
        change (t : ℂ) * t = (hH.eigenvalues k : ℂ)
        rw [← Complex.ofReal_mul,← pow_two, Real.sq_sqrt (hD.eigenvalues_nonneg k)]
      rw [← ht]
      ring
    · intro l _ hl
      simp [Matrix.mul_diagonal,Function.comp_def,he l hl]
    · simp
  · have he (i : ι) : hH.eigenvalues i = 0 := by
      by_contra ht
      exact hh ⟨i,ht⟩
    refine ⟨0,?_⟩
    rw [hH.spectral_theorem]
    simp [Function.comp_def,he,outer]

theorem normalized_qubit_qutrit_terminal
    (B C : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : (qubitForm 1 B C).PosSemidef)
    (hG : (partialTranspose (qubitForm 1 B C)).PosSemidef)
    (hr : (qubitForm 1 B C).rank ≤ 3 ∨ (partialTranspose (qubitForm 1 B C)).rank ≤ 3 ∨
      ((qubitForm 1 B C).rank = 4 ∧ (partialTranspose (qubitForm 1 B C)).rank = 4)) :
    SchmidtNumberLE 1 (qubitForm 1 B C) := by
  have hx := (qubitForm_one_psd_iff B C).mp hH
  rw [pt_qubitForm] at hG hr
  have hy : (C-Bᴴ*B).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using (qubitForm_one_psd_iff Bᴴ C).mp hG
  have hC : C.IsHermitian := by
    convert hx.isHermitian.add (isHermitian_mul_conjTranspose_self B) using 1
    abel
  rw [qubitForm_one_rank _ _ hC,qubitForm_one_rank _ _ hC,Fintype.card_fin,
    Matrix.conjTranspose_conjTranspose] at hr
  have hc : (C-B*Bᴴ).rank ≤ 1 ∧ (C-Bᴴ*B).rank ≤ 1 := by
    have ht : (C-B*Bᴴ).trace = (C-Bᴴ*B).trace := by
      rw [Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_mul_comm B Bᴴ]
    rcases hr with h | h | ⟨h,h'⟩
    · have hzero := hermitian_zero_of_rank_zero _ hx.isHermitian (by omega)
      have hzero' := hy.trace_eq_zero_iff.mp (by simpa [hzero] using ht.symm)
      simp [hzero,hzero']
    · have hzero := hermitian_zero_of_rank_zero _ hy.isHermitian (by omega)
      have hzero' := hx.trace_eq_zero_iff.mp (by simpa [hzero] using ht)
      simp [hzero,hzero']
    · omega
  obtain ⟨x,hx'⟩ := psd_rank_le_one_outer _ hx hc.1
  obtain ⟨y,hy'⟩ := psd_rank_le_one_outer _ hy hc.2
  exact normalized_rankOne_defects_three B C x y hx' hy'

end PPT.Low.Normalized

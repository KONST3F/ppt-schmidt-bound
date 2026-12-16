import PPT.Low.Normalized
import PPT.Low.QubitClosed
import PPT.RankSplit.TwoByThreeNormalize
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp

namespace PPT.Low.SingularUpper
open scoped ComplexOrder ComplexConjugate BigOperators
open Matrix PPT.Concrete
open PPT.Low.NormalSpectrum
open PPT.Low.Normalized (schmidt_add schmidt_product_atom)

noncomputable def pivotKet {ι : Type*} (H : Matrix ι ι ℂ) (k : ι) : ι → ℂ :=
  fun i => H i k / (Real.sqrt (H k k).re : ℂ)

def ket {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec v (star v)

theorem psd_col_eq_zero_of_diag_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) (k : ι) (hk : H k k = 0) :
    ∀ i, H i k = 0 := by
  let e : ι → ℂ := Pi.single k 1
  have hh : H.mulVec e = H.col k := Matrix.mulVec_single_one H k
  have he : star e ⬝ᵥ H.mulVec e = 0 := by
    rw [hh]
    simp [e,Pi.single_apply,dotProduct,Matrix.col,hk,apply_ite]
  have hw := hH.dotProduct_mulVec_zero_iff.mp he
  rw [hh] at hw
  exact congrFun hw

theorem psd_pivot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.PosSemidef) (k : ι) :
    let v := pivotKet H k
    (H - ket v).PosSemidef ∧ ∀ i, (H-ket v) i k = 0 := by
  let c := (H k k).re
  have hc : 0 ≤ c := (Complex.nonneg_iff.mp hH.diag_nonneg).1
  have his : (c : ℂ) = H k k := Complex.ext (Complex.ofReal_re _) (by
    rw [Complex.ofReal_im]
    exact (Complex.nonneg_iff.mp hH.diag_nonneg).2)
  change (H - ket (pivotKet H k)).PosSemidef ∧ ∀ i, (H-ket (pivotKet H k)) i k = 0
  rcases hc.eq_or_lt with hc0 | hcp
  · have hh : H k k = 0 := by rw [← his,← hc0]; simp
    have hz := psd_col_eq_zero_of_diag_eq_zero H hH k hh
    have hket : ket (pivotKet H k) = 0 := by ext i j; simp [ket,pivotKet,hz,Matrix.vecMulVec_apply]
    rw [hket,sub_zero]
    exact ⟨hH,hz⟩
  let A : Matrix Unit Unit ℂ := Matrix.diagonal (fun _ => (c : ℂ))
  let B : Matrix Unit ι ℂ := fun _ j => H k j
  let f : Unit ⊕ ι → ι := Sum.elim (fun _ => k) id
  have ha : A.PosDef := Matrix.PosDef.diagonal (fun _ =>
    Complex.pos_iff.mpr ⟨by simpa using hcp,by simp⟩)
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hcp.ne'
  have haunit : IsUnit A.det := by
    rw [Matrix.det_unique]
    simpa [A] using isUnit_iff_ne_zero.mpr hcne
  have : Invertible A := Matrix.invertibleOfIsUnitDet A haunit
  have hs : (Matrix.fromBlocks A B Bᴴ H).PosSemidef := by
    have heq : H.submatrix f f = Matrix.fromBlocks A B Bᴴ H := by
      ext (i|i) (j|j)
      · cases i; cases j; simpa [f,A] using his.symm
      · rfl
      · exact (hH.isHermitian.apply _ _).symm
      · rfl
    exact heq ▸ hH.submatrix f
  have hschur := (Matrix.PosDef.fromBlocks₁₁ B H ha).mp hs
  have hr : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 hcp
  have hn : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = c := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt hcp.le]
  have hinv : A⁻¹ = Matrix.diagonal (fun _ : Unit => (c : ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    change Matrix.diagonal (fun _ : Unit => (c : ℂ)) *
      Matrix.diagonal (fun _ : Unit => (c : ℂ)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal]
    simp [hcne,Matrix.diagonal_one]
  have hprod : Bᴴ*A⁻¹*B = ket (pivotKet H k) := by
    ext i j
    rw [hinv,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Fintype.sum_unique,B,ket,
      Matrix.vecMulVec_apply,pivotKet,Pi.star_apply,Complex.star_def,
      map_div₀,Complex.conj_ofReal,← his]
    change star (H k i) * (c : ℂ)⁻¹ * H k j =
      H i k / (Real.sqrt ((c : ℂ).re) : ℂ) *
        (conj (H j k) / (Real.sqrt ((c : ℂ).re) : ℂ))
    simp only [Complex.ofReal_re,Complex.star_def]
    rw [show conj (H k i) = H i k from hH.isHermitian.apply _ _,
      show conj (H j k) = H k j from hH.isHermitian.apply _ _]
    rw [← ht]
    field_simp
  refine ⟨by rwa [hprod] at hschur, ?_⟩
  intro i
  simp only [Matrix.sub_apply,ket,Matrix.vecMulVec_apply,Pi.star_apply,pivotKet,Complex.star_def,
    map_div₀,Complex.conj_ofReal,← his]
  change H i k - (H i k / (Real.sqrt c : ℂ)) * (conj (c : ℂ) / (Real.sqrt c : ℂ)) = 0
  rw [Complex.conj_ofReal,← ht]
  field_simp; ring

def forgetPivot {A : Type} {n : Nat} (w : Fin (n+1)) (p : A × Fin n) : A × Fin (n+1) :=
  (p.1,w.succAbove p.2)

theorem lift_zero_B_coordinate {A : Type} {n r : Nat} (w : Fin (n+1))
    (H : Matrix (A × Fin (n+1)) (A × Fin (n+1)) ℂ)
    (hrow : ∀ a i, H (a,w) i = 0) (hcol : ∀ a i, H i (a,w) = 0)
    (hc : SchmidtNumberLE r (H.submatrix (forgetPivot w) (forgetPivot w))) :
    SchmidtNumberLE r H := by
  obtain ⟨I,F,X,hX,hRX⟩ := hc
  let Y : (A × Fin (n+1)) → I → ℂ :=
    fun p t => Fin.insertNth (α := fun _ => ℂ) w 0 (fun j => X (p.1,j) t) p.2
  refine ⟨I,F,Y,?_,?_⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩
    induction i using w.succAboveCases
    · simp [Y,PPT.ip_zero_left,hrow]
    · rename_i i
      induction j using w.succAboveCases
      · simp [Y,PPT.ip_zero_right,hcol]
      · rename_i j
        simpa [Y,forgetPivot] using hX (a,i) (b,j)
  · intro l
    obtain ⟨L,R,hLR⟩ := (rankLE_iff_factor _).mp (hRX l)
    apply (rankLE_iff_factor _).mpr
    let RR : Matrix (Fin r) (Fin (n+1)) ℂ := fun t => Fin.insertNth (α := fun _ => ℂ) w 0 (R t)
    refine ⟨L,RR,?_⟩
    ext i j
    induction j using w.succAboveCases
    · change Fin.insertNth (α := fun _ => ℂ) w 0 (fun j => X (i,j) l) w =
        ∑ t, L i t * RR t w
      simp [RR]
    · rename_i j
      change Fin.insertNth (α := fun _ => ℂ) w 0 (fun j => X (i,j) l) (w.succAbove j) =
        ∑ t, L i t * RR t (w.succAbove j)
      simp only [RR,Fin.insertNth_apply_succAbove]
      exact congrFun (congrFun hLR i) j

theorem pt_forgetPivot {n : Nat} (w : Fin (n+1))
    (H : Matrix (Fin 2 × Fin (n+1)) (Fin 2 × Fin (n+1)) ℂ) :
    partialTranspose (H.submatrix (forgetPivot w) (forgetPivot w)) =
      (partialTranspose H).submatrix (forgetPivot w) (forgetPivot w) := rfl

set_option maxHeartbeats 800000 in
theorem coordinate_zero_upper_three
    (A B C : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3)
    (hAzero : A w w = 0)
    (hH : (qubitForm A B C).PosSemidef)
    (hG : (partialTranspose (qubitForm A B C)).PosSemidef) :
    SchmidtNumberLE 1 (qubitForm A B C) := by
  let H := qubitForm A B C
  let G := partialTranspose H
  let u : Fin 2 × Fin 3 := (0,w)
  let k : Fin 2 × Fin 3 := (1,w)
  have hHdiag : H u u = 0 := by simpa [H,u,qubitForm] using hAzero
  have hGdiag : G u u = 0 := hHdiag
  have hH0 := psd_col_eq_zero_of_diag_eq_zero H hH u hHdiag
  have hG0 := psd_col_eq_zero_of_diag_eq_zero G hG u hGdiag
  have hH01 (p : Fin 3) : H (0,p) k = 0 := hG0 (1,p)
  have hG01 (p : Fin 3) : G (0,p) k = 0 := hH0 (1,p)
  have hShare (i : Fin 2 × Fin 3) : H i k = G i k := by
    obtain ⟨i,p⟩ := i
    fin_cases i
    · exact (hH01 p).trans (hG01 p).symm
    · rfl
  let v := pivotKet H k
  have hV0 (p : Fin 3) : v (0,p) = 0 := by
    simp [v,pivotKet,hH01]
  have hVeq : pivotKet G k = v := by
    funext j
    simp only [v,pivotKet,← hShare]
  let K := H - ket v
  obtain ⟨hK,hK1⟩ := psd_pivot H hH k
  have hptK : partialTranspose K = G - ket v := by
    ext ⟨i,p⟩ ⟨j,q⟩
    fin_cases i <;> fin_cases j <;> simp [K,G,partialTranspose,ket,Matrix.vecMulVec_apply,hV0]
  have hptPSD : (partialTranspose K).PosSemidef := by
    rw [hptK,← hVeq]
    exact (psd_pivot G hG k).1
  have hK0 (i : Fin 2 × Fin 3) : K i u = 0 := by
    simpa [K,ket,Matrix.vecMulVec_apply,u,hV0] using hH0 i
  have hkcol (a : Fin 2) (i : Fin 2 × Fin 3) : K i (a,w) = 0 := by
    fin_cases a
    · exact hK0 i
    · exact hK1 i
  have hK' : K.PosSemidef := hK
  have hkrow (a : Fin 2) (i : Fin 2 × Fin 3) : K (a,w) i = 0 := by
    calc
      K (a,w) i = star (K i (a,w)) := (hK'.isHermitian.apply _ _).symm
      _ = 0 := by rw [hkcol,star_zero]
  let L := K.submatrix (forgetPivot w) (forgetPivot w)
  have hLp : L.PosSemidef := hK.submatrix _
  have hLpt : (partialTranspose L).PosSemidef := by
    change (partialTranspose (K.submatrix (forgetPivot w) (forgetPivot w))).PosSemidef
    rw [pt_forgetPivot]
    exact hptPSD.submatrix _
  have hLsep := PPT.Low.ppt_two_by_two L hLp hLpt
  have hKsep := lift_zero_B_coordinate w K hkrow hkcol hLsep
  have hvSep : SchmidtNumberLE 1 (ket v) := by
    let a : Fin 2 → ℂ := fun i => if i = 0 then 0 else 1
    have hvEq : v = fun p => a p.1 * v (1,p.2) := by
      funext ⟨i,p⟩
      fin_cases i <;> simp [a,hV0]
    exact (congrArg ket hvEq).symm ▸ (schmidt_product_atom a (fun p => v (1,p)))
  have hsep := schmidt_add hKsep hvSep
  change SchmidtNumberLE 1 H
  simpa only [K, sub_add_cancel] using hsep

open PPT.RankSplit in
theorem singular23_closed (A B C : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : IsPhysicalPPT (qubitBlock A B C)) (hdet : A.det = 0) :
    PPT.SchmidtLE 1 (qubitBlock A B C) := by
  classical
  have ha := psd_upper_qubitBlock hH.1
  let hA := ha.isHermitian
  let U : Matrix (Fin 3) (Fin 3) ℂ := hA.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hd := hA.det_eq_prod_eigenvalues
  rw [hdet] at hd
  obtain ⟨w,_,hw⟩ := Finset.prod_eq_zero_iff.mp hd.symm
  have hW : Uᴴ*A*U = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    simpa [U,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  let A' := Uᴴ * A * U
  let B' := Uᴴ * B * U
  let C' := Uᴴ * C * U
  have hRight : rightFilter Uᴴ (qubitBlock A B C) = qubitBlock A' B' C' := by
    rw [rightFilter_qubitBlock,Matrix.conjTranspose_conjTranspose]
  have hR := rightFilter_ppt Uᴴ hH
  rw [hRight] at hR
  have hz : A' w w = 0 := by
    change (Uᴴ*A*U) w w = 0
    rw [hW]
    have hw' : hA.eigenvalues w = 0 := by
      simpa only [RCLike.ofReal_re,map_zero] using congrArg (RCLike.re (K := ℂ)) hw
    simp [Function.comp_def,hw']
  have hs : PPT.SchmidtLE 1 (qubitBlock A' B' C') :=
    coordinate_zero_upper_three A' B' C' w hz hR.1 hR.2
  rw [← hRight] at hs
  have hr := rightFilter_schmidt U hs
  rwa [rightFilter_undo hU] at hr

end PPT.Low.SingularUpper

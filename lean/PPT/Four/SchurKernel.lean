import PPT.RankSplit.RightNormalize
import PPT.Low.QubitClosed
import PPT.EndToEnd.Coverage

/-! From a common kernel direction in the off-diagonal blocks of a strictly
positive qubit compression to an explicit Schur elimination. -/
namespace PPT.Four
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

abbrev CMat (I : Type*) := Matrix I I ℂ
abbrev W := Option (Fin 3)
abbrev QMat := CMat (Bool × W)
abbrev CoreMat := CMat (Bool × Fin 3)

def commonPivot (R : QMat) : Prop := ∀ a b : Bool, a≠b → ∀ j : W,
  R (a,none) (b,j)=0

theorem diagonal_left_filter {B : Type} (c : Bool → ℂ) (R : CMat (Bool × B))
    (a b : Bool) (x y : B) :
    PPT.Concrete.leftFilter (diagonal c) R (a,x) (b,y) = c a * (star (c b)*R (a,x) (b,y)) := by
  rw [PPT.Concrete.leftFilter_apply]
  cases b <;> simp [Matrix.diagonal_apply, mul_comm]

def pivotRoot (R : QMat) (i : Bool) : ℂ := Real.sqrt (R (i,none) (i,none)).re

theorem pivot_root_real (R : QMat) (i : Bool) : star (pivotRoot R i)=pivotRoot R i := by
  simp [pivotRoot]

theorem pivot_root_nonzero {R : QMat} (hR : R.PosDef) (i : Bool) : pivotRoot R i≠0 := by
  have t := (Complex.pos_iff.mp (hR.diag_pos (i:=(i,none)))).1
  unfold pivotRoot
  exact_mod_cast Real.sqrt_ne_zero'.mpr t

theorem pivot_root_squared {R : QMat} (hR : R.PosDef) (i : Bool) :
    pivotRoot R i * pivotRoot R i = R (i,none) (i,none) := by
  have t := Complex.pos_iff.mp (hR.diag_pos (i:=(i,none)))
  unfold pivotRoot
  rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt t.1.le]
  exact PPT.Concrete.complex_of_real_im_zero t.2.symm

def firstScale (R : QMat) : CMat Bool := diagonal (fun i => (pivotRoot R i)⁻¹)
def firstUnscale (R : QMat) : CMat Bool := diagonal (pivotRoot R)

theorem pivot_scale_inverse {R : QMat} (hR : R.PosDef) : firstUnscale R*firstScale R = 1 := by
  rw [firstUnscale,firstScale,Matrix.diagonal_mul_diagonal]
  have t : (fun i => pivotRoot R i * (pivotRoot R i)⁻¹) = fun _ => 1 :=
    funext fun _ => mul_inv_cancel₀ (pivot_root_nonzero hR _)
  rw [t,Matrix.diagonal_one]

def normalizedPivot (R : QMat) : QMat := PPT.Concrete.leftFilter (firstScale R) R

theorem norm_pivot_identity {R : QMat} (hR : R.PosDef) (a : Bool) :
    normalizedPivot R (a,none) (a,none)=1 := by
  unfold normalizedPivot firstScale
  rw [diagonal_left_filter,star_inv₀,pivot_root_real,← pivot_root_squared hR]
  have hn := pivot_root_nonzero hR a
  field_simp

theorem norm_pivot_kernel {R : QMat} (hk : commonPivot R) : commonPivot (normalizedPivot R) := by
  intro a b h j
  unfold normalizedPivot firstScale
  rw [diagonal_left_filter,hk a b h,mul_zero,mul_zero]

theorem diag_inverse_ppt {R : QMat} (hR : PPT.IsPPT R) : PPT.IsPPT (normalizedPivot R) := by
  exact PPT.act_ppt _ _ hR

def coupling (M : QMat) (a : Bool) (j : Fin 3) : ℂ := M (a,some j) (a,none)

def coreRemainder (M : QMat) : CoreMat :=
  fun p q => M (p.1,some p.2) (q.1,some q.2) - PPT.pivot (coupling M) (p.1,some p.2) (q.1,some q.2)

theorem normalized_block_identity (M : QMat) (hm : M.IsHermitian) (hz : commonPivot M)
    (h1 : ∀ a : Bool, M (a,none) (a,none)=1) : M = PPT.block (coupling M) (coreRemainder M) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hmE (x y : Bool × W) : star (M y x)=M x y := congrFun (congrFun hm x) y
  have hR (a b : Bool) (hne : a≠b) (j : W) : M (a,j) (b,none)=0 := by
    rw [← hmE, hz b a (Ne.symm hne) j,star_zero]
  cases i <;> cases j
  · by_cases eq : a=b
    · subst b
      simp [PPT.block,PPT.pad,PPT.pivot,PPT.entry,h1]
    · simp [PPT.block,PPT.pad,PPT.pivot,eq,hz a b eq none]
  · rename_i j
    by_cases eq : a=b
    · subst b
      simp [PPT.block,PPT.pad,PPT.pivot,PPT.entry,coupling,PPT.Concrete.bar_complex,hmE]
    · simp [PPT.block,PPT.pad,PPT.pivot,eq,hz a b eq (some j)]
  · rename_i i
    by_cases eq : a=b
    · subst b
      simp [PPT.block,PPT.pad,PPT.pivot,PPT.entry,coupling]
    · simp [PPT.block,PPT.pad,PPT.pivot,eq,hR a b eq (some i)]
  · simp [PPT.block,PPT.pad,coreRemainder]

theorem qubit_common_pivot_schmidt (low : PPT.EndToEnd.LowRect ℂ 3) (R : QMat)
    (hR : R.PosDef) (hp : PPT.IsPPT R) (hk : commonPivot R) : PPT.SchmidtLE 1 R := by
  have hN := diag_inverse_ppt hp
  have hH := ((PPT.Concrete.ppt_iff_posSemidef _).mp hN).1.isHermitian
  have eq := normalized_block_identity (normalizedPivot R) hH (norm_pivot_kernel hk) (norm_pivot_identity hR)
  rw [eq] at hN
  have hC := low _ (PPT.schur_ppt hN)
  have hB := PPT.sep_schmidt (PPT.block_separable (coupling (normalizedPivot R)) hC)
  rw [← eq] at hB
  have hD := PPT.Concrete.leftFilter_schmidt (firstUnscale R) hB
  rwa [normalizedPivot,PPT.Concrete.leftFilter_comp,pivot_scale_inverse hR,PPT.Concrete.leftFilter_one] at hD

end
end PPT.Four

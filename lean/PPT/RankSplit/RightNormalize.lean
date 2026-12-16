import PPT.RankSplit.Reduce
import PPT.Concrete.Filters

/-! Right local filters: exact block transport, PPT preservation, rank and
Schmidt invariance, and positive definite pivot normalization. -/
namespace PPT.RankSplit
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def swapC (R : CMat (A × B)) : CMat (B × A) := PPT.swap R

omit [DecidableEq A] [DecidableEq B] in
theorem swapC_mul (R S : CMat (A × B)) : swapC (R*S) = swapC R*swapC S := by
  ext i j
  change (R*S) i.swap j.swap = (swapC R*swapC S) i j
  simp only [Matrix.mul_apply,swapC]
  exact (Equiv.sum_comp (Equiv.prodComm B A) (fun k : A × B => R i.swap k*S k j.swap)).symm

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem swapC_ct (R : CMat (A × B)) : swapC Rᴴ=(swapC R)ᴴ := rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem swapC_kron (R : CMat A) (S : CMat B) : swapC (R ⊗ₖ S) = S ⊗ₖ R := by
  ext i j
  simp [swapC,PPT.swap,mul_comm]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem swapC_twice (R : CMat (A × B)) : swapC (swapC R)=R := by ext i j; rfl

def rightFilter (T : CMat B) (R : CMat (A × B)) : CMat (A × B) := ((1:CMat A) ⊗ₖ T)*R*((1:CMat A) ⊗ₖ T)ᴴ

omit [DecidableEq B] in
theorem rightFilter_swap (T : CMat B) (R : CMat (A × B)) :
    rightFilter T R = swapC (PPT.Concrete.leftFilter T (swapC R)) := by
  rw [PPT.Concrete.leftFilter_congr,swapC_mul,swapC_mul,swapC_ct,swapC_kron,swapC_twice]
  rfl

omit [DecidableEq B] in
theorem rightFilter_apply (T : CMat B) (R : CMat (A × B)) (i j : A × B) :
    rightFilter T R i j = ∑ b, T i.2 b * ∑ d, star (T j.2 d) * R (i.1,b) (j.1,d) := by
  rw [rightFilter_swap]
  change PPT.Concrete.leftFilter T (swapC R) i.swap j.swap = _
  rw [PPT.Concrete.leftFilter_apply]
  rfl

omit [DecidableEq B] in
theorem pt_rightFilter (T : CMat B) (R : CMat (A × B)) :
    pt (rightFilter T R) = rightFilter T (pt R) := by
  ext i j
  change rightFilter T R (j.1,i.2) (i.1,j.2) = _
  rw [rightFilter_apply,rightFilter_apply]
  rfl

omit [DecidableEq B] in
theorem rightFilter_ppt (T : CMat B) {R : CMat (A × B)} (hR : IsPhysicalPPT R) :
    IsPhysicalPPT (rightFilter T R) := by
  refine ⟨hR.1.mul_mul_conjTranspose_same _,?_⟩
  rw [pt_rightFilter]
  exact hR.2.mul_mul_conjTranspose_same _

omit [DecidableEq B] in
theorem rightFilter_schmidt (T : CMat B) {R : CMat (A × B)} {r : Nat}
    (hR : PPT.SchmidtLE r R) : PPT.SchmidtLE r (rightFilter T R) := by
  rw [rightFilter_swap]
  exact PPT.swap_schmidt (PPT.Concrete.leftFilter_schmidt T (PPT.swap_schmidt hR))

omit [DecidableEq B] in
theorem rightFilter_comp (L T : CMat B) (R : CMat (A × B)) :
    rightFilter L (rightFilter T R) = rightFilter (L*T) R := by
  unfold rightFilter
  have e : ((1:CMat A) ⊗ₖ (L*T)) = ((1:CMat A) ⊗ₖ L)*((1:CMat A) ⊗ₖ T) := by
    rw [← Matrix.mul_kronecker_mul,one_mul]
  rw [e,Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

theorem rightFilter_one (R : CMat (A × B)) : rightFilter (1:CMat B) R = R := by
  simp [rightFilter]

theorem rightFilter_undo {L T : CMat B} (h : L*T=1) (R : CMat (A × B)) :
    rightFilter L (rightFilter T R)=R := by rw [rightFilter_comp,h,rightFilter_one]

omit [DecidableEq B] in
theorem rightFilter_rank_upper (T : CMat B) (R : CMat (A × B)) : (rightFilter T R).rank ≤ R.rank :=
  (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)

theorem rightFilter_rank {L T : CMat B} (h : L*T=1) (R : CMat (A × B)) :
    (rightFilter T R).rank=R.rank := by
  apply le_antisymm (rightFilter_rank_upper T R)
  have t := rightFilter_rank_upper L (rightFilter T R)
  rwa [rightFilter_undo h] at t

def sliceMat (R : CMat (A × B)) (j k : A) : CMat B := fun p q => R (j,p) (k,q)

omit [DecidableEq B] in
theorem rightFilter_slice (T : CMat B) (R : CMat (A × B)) (j k : A) :
    sliceMat (rightFilter T R) j k = T*(sliceMat R j k)*Tᴴ := by
  ext p q
  change rightFilter T R (j,p) (k,q) = (T*(sliceMat R j k)*Tᴴ) p q
  rw [rightFilter_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,Finset.mul_sum,sliceMat]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [Fintype A] [DecidableEq A] in
theorem matrix_posDef_normalize (M : CMat B) (hp : M.PosDef) :
    ∃ (T L : CMat B), L*T=1 ∧ T*L=1 ∧ T*M*Tᴴ=1 := by
  obtain ⟨L,hL⟩ := PPT.Concrete.posSemidef_has_gram hp.posSemidef
  have dm : M.det≠0 := (hp.posSemidef.posDef_iff_det_ne_zero).mp hp
  have dL : L.det≠0 := by
    intro H
    apply dm
    rw [← hL,Matrix.det_mul,H,zero_mul]
  have hUnit : IsUnit L.det := isUnit_iff_ne_zero.mpr dL
  exact ⟨L⁻¹,L,Matrix.mul_nonsing_inv L hUnit,Matrix.nonsing_inv_mul L hUnit,by
    calc
      L⁻¹*M*(L⁻¹)ᴴ = (L⁻¹*L)*(L⁻¹*L)ᴴ := by rw [← hL,Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul L hUnit,Matrix.conjTranspose_one,mul_one]⟩

end
end PPT.RankSplit

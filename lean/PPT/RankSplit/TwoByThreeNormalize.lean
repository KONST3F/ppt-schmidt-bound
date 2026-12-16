import PPT.RankSplit.RightNormalize

/-! A nonsingular qubit pivot can be normalized to the identity without
altering either rank, PPT, or the Schmidt-number question. -/
namespace PPT.RankSplit
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def qubitBlock (A B C : CMat ι) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  fun i j => if i.1 = 0 then if j.1 = 0 then A i.2 j.2 else Bᴴ i.2 j.2
    else if j.1 = 0 then B i.2 j.2 else C i.2 j.2

omit [Fintype ι] [DecidableEq ι] in
theorem block_slice (A B C : CMat ι) (i j : Fin 2) :
    sliceMat (qubitBlock A B C) i j =
      if i=0 then if j=0 then A else Bᴴ else if j=0 then B else C := by
  ext a b
  by_cases h : i=0 <;> by_cases q : j=0 <;> simp [qubitBlock,sliceMat,h,q]

omit [DecidableEq ι] in
theorem rightFilter_qubitBlock (T A B C : CMat ι) :
    rightFilter T (qubitBlock A B C) = qubitBlock (T*A*Tᴴ) (T*B*Tᴴ) (T*C*Tᴴ) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  have t := congrFun (congrFun (rightFilter_slice T (qubitBlock A B C) i j) p) q
  rw [block_slice] at t
  have E : (T*B*Tᴴ)ᴴ=T*Bᴴ*Tᴴ := by simp [Matrix.mul_assoc]
  have Er : star ((T*B*Tᴴ) q p) = (T*Bᴴ*Tᴴ) p q := congrFun (congrFun E p) q
  by_cases h : i=0 <;> by_cases e : j=0 <;> simpa [qubitBlock,sliceMat,h,e,Er] using t

omit [Fintype ι] [DecidableEq ι] in
theorem psd_upper_qubitBlock {A B C : CMat ι} (h : (qubitBlock A B C).PosSemidef) :
    A.PosSemidef := by
  have p := h.submatrix (fun j => ((0:Fin 2),j))
  change (sliceMat (qubitBlock A B C) 0 0).PosSemidef at p
  rw [block_slice,ite_eq_left rfl,ite_eq_left rfl] at p
  exact p

set_option maxHeartbeats 650000 in
theorem normalize_nonsingular_qubitBlock {A B C : CMat ι}
    (h : IsPhysicalPPT (qubitBlock A B C)) (ha : A.det≠0) :
    ∃ B' C' : CMat ι,
      IsPhysicalPPT (qubitBlock 1 B' C') ∧
      (qubitBlock 1 B' C').rank=(qubitBlock A B C).rank ∧
      (pt (qubitBlock 1 B' C')).rank=(pt (qubitBlock A B C)).rank ∧
      ∀ r : Nat, PPT.SchmidtLE r (qubitBlock 1 B' C') ↔ PPT.SchmidtLE r (qubitBlock A B C) := by
  obtain ⟨T,L,ginv,inv,top⟩ := matrix_posDef_normalize A
    ((psd_upper_qubitBlock h.1).posDef_iff_det_ne_zero.mpr ha)
  have W : rightFilter T (qubitBlock A B C)=qubitBlock 1 (T*B*Tᴴ) (T*C*Tᴴ) := by
    rw [rightFilter_qubitBlock,top]
  refine ⟨T*B*Tᴴ,T*C*Tᴴ,?_⟩
  rw [← W]
  refine ⟨rightFilter_ppt T h,rightFilter_rank ginv _,?_,?_⟩
  · rw [pt_rightFilter,rightFilter_rank ginv]
  · intro r
    constructor
    · intro hr
      have H := rightFilter_schmidt L hr
      rwa [rightFilter_undo ginv] at H
    · exact rightFilter_schmidt T

end
end PPT.RankSplit

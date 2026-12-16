import PPT.Four.SchurKernel
import PPT.Four.ClosedThreshold
import PPT.Low.TwoContract

/-! Concrete d=4 algebra after obtaining the geometric common kernel.
The remaining geometric assertion is named, not postulated as an axiom. -/
namespace PPT.Four
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker

noncomputable section

abbrev QA := Sum Bool (Fin 2)
abbrev QB := Option (Fin 3)
abbrev FrameMat := CMat (QA × QB)

def coords (U : CMat QA) (V : CMat QB) (R : FrameMat) : FrameMat :=
  PPT.RankSplit.rightFilter V (PPT.Concrete.leftFilter U R)

def retaining (R : FrameMat) : QMat := PPT.restrictLeft R Sum.inl

/-- The basis-form incidence statement: after invertible local coordinate
changes, the first two rows have both off-diagonal blocks vanishing on the
same last-subsystem coordinate. No positivity or Schmidt claim is in the witness. -/
def CommonKernelFrameGate : Prop := ∀ R : FrameMat, R.PosDef → (PPT.RankSplit.pt R).PosSemidef →
  ∃ (U : CMat QA) (V : CMat QB), IsUnit U.det ∧ IsUnit V.det ∧ commonPivot (retaining (coords U V R))

theorem right_filter_posDef {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {T : CMat B} (hT : IsUnit T.det) {R : CMat (A × B)} (hR : R.PosDef) :
    (PPT.RankSplit.rightFilter T R).PosDef := by
  unfold PPT.RankSplit.rightFilter
  apply hR.mul_mul_conjTranspose_same
  intro x y he
  let inverse := ((1:CMat A) ⊗ₖ T⁻¹)
  have ei : ((1:CMat A) ⊗ₖ T)*inverse = 1 := by
    unfold inverse
    rw [← Matrix.mul_kronecker_mul,one_mul,Matrix.mul_nonsing_inv T hT,Matrix.one_kronecker_one]
  simpa only [Matrix.vecMul_vecMul,ei,Matrix.vecMul_one] using congrArg (fun w => w ᵥ* inverse) he

theorem retained_pd {R : FrameMat} (hR : R.PosDef) : (retaining R).PosDef := by
  let f : Bool × QB → QA × QB := fun i => (Sum.inl i.1,i.2)
  have hf : Function.Injective f := by
    intro p q eq
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst eq)) (congrArg (fun q : QA × QB => q.2) eq)
  exact hR.submatrix hf

theorem framed_four_strict (low : PPT.EndToEnd.LowRect ℂ 3) (ind : CommonKernelFrameGate)
    (R : FrameMat) (hR : R.PosDef) (hΓ : (PPT.RankSplit.pt R).PosSemidef) :
    PPT.SchmidtLE 3 R := by
  obtain ⟨U,V,hU,hV,hC⟩ := ind R hR hΓ
  let M := coords U V R
  have pM : PPT.RankSplit.IsPhysicalPPT M := PPT.RankSplit.rightFilter_ppt V
    (PPT.Concrete.leftFilter_ppt U ⟨hR.posSemidef,hΓ⟩)
  have dM : M.PosDef := right_filter_posDef hV (PPT.Concrete.leftFilter_posDef hU hR)
  have hM := (PPT.Concrete.ppt_iff_posSemidef M).mpr pM
  have hCp : PPT.IsPPT (retaining M) := PPT.restrict_ppt hM Sum.inl
  have hC1 := qubit_common_pivot_schmidt low (retaining M) (retained_pd dM) hCp hC
  have sep := PPT.EndToEnd.rank_one_is_separable hC1
  have S := PPT.schmidt_lift (m:=2) (PPT.Concrete.frameOfFintype _) hM.1 sep
  have T := PPT.RankSplit.rightFilter_schmidt V⁻¹ S
  change PPT.SchmidtLE 3 (PPT.RankSplit.rightFilter V⁻¹ (PPT.RankSplit.rightFilter V (PPT.Concrete.leftFilter U R))) at T
  rw [PPT.RankSplit.rightFilter_undo (Matrix.nonsing_inv_mul V hV)] at T
  exact (PPT.Concrete.leftFilter_schmidt_iff U hU R 3).mp T

theorem frameGoal_to_finFour_strict (low : PPT.EndToEnd.LowRect ℂ 3) (ind : CommonKernelFrameGate)
    (R : MatD 4) (hR : R.PosDef) (hΓ : (PPT.RankSplit.pt R).PosSemidef) : PPT.SchmidtLE 3 R := by
  let eA : QA ≃ Fin 4 := Fintype.equivOfCardEq (by simp [Fintype.card_sum,Fintype.card_fin])
  let eB : QB ≃ Fin 4 := Fintype.equivOfCardEq (by simp)
  let M : FrameMat := PPT.Low.reindexBoth eA eB R
  have eq : M = R.submatrix (eA.prodCongr eB) (eA.prodCongr eB) := rfl
  have pdM : M.PosDef := eq.symm ▸ hR.submatrix (eA.prodCongr eB).injective
  have pptM : PPT.IsPPT M := PPT.Low.reindexBoth_ppt eA eB ((PPT.Concrete.ppt_iff_posSemidef R).mpr ⟨hR.posSemidef,hΓ⟩)
  have hpt := ((PPT.Concrete.ppt_iff_posSemidef M).mp pptM).2
  have s := framed_four_strict low ind M pdM hpt
  have r := PPT.Low.reindexBoth_schmidt eA.symm eB.symm s
  have E : PPT.Low.reindexBoth eA.symm eB.symm M = R := by
    funext p q
    change R (eA (eA.symm p.1),eB (eB.symm p.2)) (eA (eA.symm q.1),eB (eB.symm q.2))=R p q
    simp
  rwa [E] at r

/-- All analytic/algebraic d=4 steps, including singular matrices, with only
the stated geometric frame assertion and the 2×3 result supplied. -/
theorem four_region_from_common_kernel (low : PPT.EndToEnd.LowRect ℂ 3) (ind : CommonKernelFrameGate) :
    PPT.EndToEnd.Goal ℂ 4 := by
  intro ρ hp
  exact square_schmidt_threshold_from_strict (n:=3) (frameGoal_to_finFour_strict low ind) ρ
    ((PPT.Concrete.ppt_iff_posSemidef ρ).mp hp)

end
end PPT.Four

import PPT.Four.FrameGate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Equiv.Option

/-! From the ordinary product-vector incidence equations to the adapted
basis gate. No intersection-existence theorem is asserted here. -/
namespace PPT.Four
open Matrix Module
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

private theorem basis_sum_extend_inl {I V : Type*} [AddCommGroup V] [Module ℂ V]
    {u : I→V} (h : LinearIndependent ℂ u) (i : I) : (Basis.sumExtend h) (.inl i) = u i := by
  classical
  unfold Basis.sumExtend
  rw [Basis.reindex_apply,Basis.extend_apply_self]
  rfl

theorem extend_columns {I W : Type*} [Fintype I] [Fintype W] {k : Nat}
    {u : I → W → ℂ} (hu : LinearIndependent ℂ u)
    (hc : Fintype.card W = Fintype.card I+k) :
    ∃ b : Basis (I ⊕ Fin k) ℂ (W → ℂ), ∀ i, b (.inl i)=u i := by
  classical
  let β := Basis.sumExtend hu
  let J := Basis.sumExtendIndex hu
  let _ : Finite (I ⊕ J) := β.linearIndependent.finite
  let _ : Finite J := Finite.of_injective (Sum.inr : J → I ⊕ J) Sum.inr_injective
  let _ : Fintype J := Fintype.ofFinite J
  have K : Module.finrank ℂ (W→ℂ)=Fintype.card (I ⊕ J) := Module.finrank_eq_card_basis β
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,hc] at K
  have card : Fintype.card J=Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
  let e : I ⊕ J ≃ I ⊕ Fin k := Equiv.sumCongr (.refl _) (Fintype.equivOfCardEq card)
  refine ⟨β.reindex e,fun i => ?_⟩
  rw [Basis.reindex_apply]
  change β (.inl i)=u i
  exact basis_sum_extend_inl hu i

private def frameRows {W : Type*} (b : Basis W ℂ (W→ℂ)) : CMat W :=
  fun i j => star (b i j)

theorem frame_rows_unit {W : Type*} [Fintype W] [DecidableEq W] (b : Basis W ℂ (W→ℂ)) :
    IsUnit (frameRows b).det := by
  let T : CMat W := fun i j => b j i
  have h : LinearIndependent ℂ T.col := b.linearIndependent
  have hT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp (Matrix.linearIndependent_col_iff_isUnit.mp h)
  have u : frameRows b=Tᴴ := rfl
  rw [u,Matrix.det_conjTranspose,isUnit_iff_ne_zero]
  intro bad
  apply isUnit_iff_ne_zero.mp hT
  simpa only [star_star,star_zero] using congrArg star bad

def productCross (R : FrameMat) (u v : QA→ℂ) (w : QB→ℂ) (j : QB) : ℂ :=
  ∑ k, w k * ∑ s, star (u s) * ∑ t, v t * R (s,j) (t,k)

/-- The two conjugated product-incidence equations, with independently
chosen nonzero vectors on the first subsystem. -/
def CommonProductGate : Prop := ∀ R : FrameMat, R.PosDef → (PPT.RankSplit.pt R).PosSemidef →
  ∃ (u : Bool → QA → ℂ) (w : QB → ℂ),
    LinearIndependent ℂ u ∧ w≠0 ∧ ∀ a b, a≠b → ∀ j, productCross R (u a) (u b) w j = 0

private theorem right_basis_with_point {w : QB → ℂ} (hw : w≠0) :
    ∃ b : Basis QB ℂ (QB→ℂ), b none=w := by
  have H : LinearIndependent ℂ (fun _ : PUnit.{1} => w) := linearIndependent_unique_iff.mpr hw
  obtain ⟨b,hb⟩ := extend_columns H (by simp : Fintype.card QB=Fintype.card PUnit.{1}+3)
  let e : PUnit.{1} ⊕ Fin 3 ≃ QB := (Equiv.sumComm PUnit.{1} (Fin 3)).trans (Equiv.optionEquivSumPUnit (Fin 3)).symm
  refine ⟨b.reindex e,?_⟩
  rw [Basis.reindex_apply]
  change b (.inl PUnit.unit)=w
  exact hb PUnit.unit

theorem common_product_implies_frame (product : CommonProductGate) : CommonKernelFrameGate := by
  intro R hR hΓ
  obtain ⟨u,w,hu,hw,hker⟩ := product R hR hΓ
  obtain ⟨p,hp⟩ := extend_columns hu (by simp : Fintype.card QA=Fintype.card Bool+2)
  obtain ⟨q,hq⟩ := right_basis_with_point hw
  let U := frameRows p
  let V := frameRows q
  have HU : IsUnit U.det := frame_rows_unit p
  have HV : IsUnit V.det := frame_rows_unit q
  refine ⟨U,V,HU,HV,?_⟩
  let M := coords U V R
  have hh : M.IsHermitian := (right_filter_posDef HV
    (PPT.Concrete.leftFilter_posDef HU hR)).isHermitian
  have cols (a b : Bool) (hne : a≠b) (j : QB) : M (Sum.inl a,j) (Sum.inl b,none)=0 := by
    change PPT.RankSplit.rightFilter V (PPT.Concrete.leftFilter U R) (Sum.inl a,j) (Sum.inl b,none) = 0
    rw [PPT.RankSplit.rightFilter_apply]
    simp_rw [PPT.Concrete.leftFilter_apply]
    have pu (b : Bool) (i : QA) : U (.inl b) i = star (u b i) := congrArg (fun z : QA→ℂ => star (z i)) (hp b)
    have qv (j : QB) : V none j = star (w j) := congrArg (fun z : QB→ℂ => star (z j)) hq
    simp_rw [pu,qv,star_star]
    apply Finset.sum_eq_zero
    intro j' _
    exact mul_eq_zero_of_right _ (hker a b hne j')
  intro a b h j
  change M (Sum.inl a,none) (Sum.inl b,j)=0
  have hE := congrFun (congrFun hh (Sum.inl a,none)) (Sum.inl b,j)
  change star (M (Sum.inl b,j) (Sum.inl a,none))=M (Sum.inl a,none) (Sum.inl b,j) at hE
  rw [cols b a (Ne.symm h) j,star_zero] at hE
  exact hE.symm

end
end PPT.Four

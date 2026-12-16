import PPT.RankSplit.HermSpace
import Mathlib.Analysis.Matrix.PosDef

/-! Support coordinates of positive matrices and their perturbations. -/
namespace PPT.RankSplit
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {r : Nat}

def supportEmbed (E : Matrix n (Fin r) ℂ) (X : CMat (Fin r)) : CMat n := E*X*Eᴴ

omit [Fintype n] [DecidableEq n] in
theorem support_embed_ct (E : Matrix n (Fin r) ℂ) {X : CMat (Fin r)} (h : Xᴴ=X) :
    (supportEmbed E X)ᴴ=supportEmbed E X := by simp [supportEmbed,Matrix.mul_assoc,h]

def supportMap (E : Matrix n (Fin r) ℂ) : Herm (Fin r) →ₗ[ℝ] Herm n where
  toFun X := ⟨supportEmbed E X, support_embed_ct E X.property⟩
  map_add' X Y := Subtype.ext (by simp [supportEmbed,Matrix.mul_add,Matrix.add_mul])
  map_smul' t X := Subtype.ext (by simp [supportEmbed])

omit [DecidableEq n] in
theorem support_retract {E : Matrix n (Fin r) ℂ} (hE : Eᴴ*E=1) (X : CMat (Fin r)) :
    Eᴴ*supportEmbed E X*E=X := by
  calc
    Eᴴ*supportEmbed E X*E= (Eᴴ*E)*X*(Eᴴ*E) := by simp [supportEmbed,Matrix.mul_assoc]
    _= X := by rw [hE,one_mul,mul_one]

omit [DecidableEq n] in
theorem support_map_injective {E : Matrix n (Fin r) ℂ} (hE : Eᴴ*E=1) : Function.Injective (supportMap E) := by
  intro X Y h
  apply Subtype.ext
  have W := congrArg (fun M : Herm n => Eᴴ*M.val*E) h
  change Eᴴ*supportEmbed E X*E = Eᴴ*supportEmbed E Y*E at W
  rwa [support_retract hE,support_retract hE] at W

omit [DecidableEq n] in
theorem support_rank {E : Matrix n (Fin r) ℂ} (hE : Eᴴ*E=1) (X : CMat (Fin r)) :
    (supportEmbed E X).rank=X.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)
  · calc
      X.rank = (Eᴴ*supportEmbed E X*E).rank := by rw [support_retract hE]
      _ ≤ (Eᴴ*supportEmbed E X).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (supportEmbed E X).rank := Matrix.rank_mul_le_right _ _

set_option maxHeartbeats 650000 in
omit [DecidableEq n] in
theorem support_psd {E : Matrix n (Fin r) ℂ} (hE : Eᴴ*E=1) (X : CMat (Fin r)) :
    (supportEmbed E X).PosSemidef ↔ X.PosSemidef := by
  constructor
  · intro h
    have H := h.conjTranspose_mul_mul_same E
    rwa [support_retract hE] at H
  · intro h
    exact h.mul_mul_conjTranspose_same E

theorem psd_has_support (A : CMat n) (hA : A.PosSemidef) :
    ∃ (E : Matrix n (Fin A.rank) ℂ) (D : CMat (Fin A.rank)),
       Eᴴ*E=1 ∧ D.PosDef ∧ A=supportEmbed E D := by
  classical
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let ls : n → ℝ := hA.isHermitian.eigenvalues
  let NZ := {i : n // ls i ≠ 0}
  have dimNZ : A.rank=Fintype.card NZ := hA.isHermitian.rank_eq_card_non_zero_eigs
  let e : Fin A.rank ≃ NZ := Fintype.equivOfCardEq ((Fintype.card_fin _).trans dimNZ)
  let E : Matrix n (Fin A.rank) ℂ := fun i j => U i (e j).1
  let D : CMat (Fin A.rank) := diagonal fun i => (ls (e i).1 : ℂ)
  have hu : Uᴴ*U=1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hE : Eᴴ*E=1 := by
    ext i j
    have F := congrFun (congrFun hu (e i).1) (e j).1
    have heq : (e i).1=(e j).1 ↔ i=j := ⟨fun h => e.injective (Subtype.ext h),congrArg (fun k => (e k).1)⟩
    change (∑ k, star (U k (e i).1) * U k (e j).1) = _
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq] using F
  have hf (i : Fin A.rank) : 0 < (ls (e i).1 : ℂ) := by
    apply Complex.zero_lt_real.mpr
    exact lt_of_le_of_ne (hA.eigenvalues_nonneg _) (Ne.symm (e i).property)
  have hp : D.PosDef := Matrix.PosDef.diagonal hf
  have hA' := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hA'
  change A = U*(diagonal fun i => (ls i : ℂ))*Uᴴ at hA'
  refine ⟨E,D,hE,hp,?_⟩
  refine hA'.trans ?_
  unfold supportEmbed
  ext i j
  change ∑ k, (U*diagonal (fun l => (ls l : ℂ))) i k * star (U j k) =
    ∑ k, (E*D) i k * star (E j k)
  simp only [D, Matrix.mul_diagonal]
  let f : n → ℂ := fun k => U i k * (ls k : ℂ) * star (U j k)
  change ∑ k : n, f k = ∑ t : Fin A.rank, f (e t).1
  rw [Equiv.sum_comp e (fun s : NZ => f s.1)]
  have hz : (∑ k : {i : n // ¬ ls i ≠ 0}, f k.1)=0 := by
    apply Finset.sum_eq_zero
    intro k _
    have h : ls k.1=0 := Classical.not_not.mp k.property
    simp [f,h]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k : n => ls k≠0) f,hz,add_zero]

end
end PPT.RankSplit

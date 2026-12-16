import PPT.RankSplit.Support
import PPT.Concrete.Frames

/-! A trace-zero direction supported on both positivity cones exists above
the extreme birank bound. -/
namespace PPT.RankSplit
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "N" => A × B

abbrev pt (M : CMat (A × B)) : CMat (A × B) := PPT.Concrete.partialTranspose M

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem pt_adj (M : CMat (A × B)) : pt Mᴴ = (pt M)ᴴ := rfl

def ptLinear : CMat N →ₗ[ℝ] CMat N where
  toFun := pt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ptHerm : Herm N →ₗ[ℝ] Herm N where
  toFun M := ⟨pt M.val,by change (pt M.val)ᴴ=pt M.val; rw [← pt_adj,herm_value]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem pt_zero : pt (0:CMat N)=0 := rfl

omit [DecidableEq A] [DecidableEq B] in
theorem trReal_zero (M : Herm N) (h : M.val.trace.re=0) : M.val.trace=0 := by
  have him : (M.val.trace).im=0 := by
    apply Complex.conj_eq_iff_im.mp
    change star M.val.trace = M.val.trace
    rw [← Matrix.trace_conjTranspose,herm_value]
  exact Complex.ext h him

def traceReal : Herm N →ₗ[ℝ] ℝ where
  toFun M := M.val.trace.re
  map_add' X Y := by
    change (Matrix.trace (X.val+Y.val)).re = _
    rw [Matrix.trace_add,Complex.add_re]
  map_smul' t X := by
    change (Matrix.trace (t • X.val)).re = t*X.val.trace.re
    rw [Matrix.trace_smul]
    simp [Complex.real_smul,Complex.mul_re]

def constraints {r s : Nat} (E : Matrix N (Fin r) ℂ) (F : Matrix N (Fin s) ℂ) :
    Herm (Fin r) × Herm (Fin s) →ₗ[ℝ] Herm N × ℝ :=
  (((ptHerm.comp (supportMap E)).comp (LinearMap.fst ℝ _ _)) -
    ((supportMap F).comp (LinearMap.snd ℝ _ _))).prod
    (traceReal.comp ((supportMap E).comp (LinearMap.fst ℝ _ _)))

omit [DecidableEq A] [DecidableEq B] in
theorem rank_split_perturbations {r s : Nat} {E : Matrix N (Fin r) ℂ} {F : Matrix N (Fin s) ℂ}
    (hE : Eᴴ*E=1) (hF : Fᴴ*F=1) (hd : (Fintype.card N)^2 + 1 < r^2+s^2) :
    ∃ (X : Herm (Fin r)) (Y : Herm (Fin s)),
      supportEmbed E X.val ≠ 0 ∧ pt (supportEmbed E X.val) = supportEmbed F Y.val ∧
       (supportEmbed E X.val).trace=0 := by
  let D := constraints E F
  have not_inj : ¬ Function.Injective D := by
    intro h
    have g := D.finrank_le_finrank_of_injective h
    simp only [Module.finrank_prod,herm_finrank,Fintype.card_fin,Module.finrank_self] at g
    omega
  obtain ⟨u,v,eq,ne⟩ := Function.not_injective_iff.mp not_inj
  have H := show D (u-v)=0 by rw [map_sub,eq,sub_self]
  let X := (u-v).1
  let Y := (u-v).2
  have e₁ : pt (supportEmbed E X.val) = supportEmbed F Y.val := by
    have h := congrArg (fun x : Herm N × ℝ => x.1.val) H
    change pt (supportEmbed E X.val)-supportEmbed F Y.val=0 at h
    exact sub_eq_zero.mp h
  have e₂ : (supportEmbed E X.val).trace.re = 0 := congrArg Prod.snd H
  have xn : supportEmbed E X.val ≠ 0 := by
    intro z
    have S : supportMap E X = 0 := Subtype.ext z
    have hX : X=0 := (support_map_injective hE) (S.trans (map_zero (supportMap E)).symm)
    have hY₀ : supportEmbed F Y.val=0 := by rw [← e₁,z,pt_zero]
    have SY : supportMap F Y=0 := Subtype.ext hY₀
    have hY : Y=0 := (support_map_injective hF) (SY.trans (map_zero (supportMap F)).symm)
    apply ne
    exact sub_eq_zero.mp (Prod.ext hX hY)
  exact ⟨X,Y,xn,e₁,trReal_zero (supportMap E X) e₂⟩

end
end PPT.RankSplit

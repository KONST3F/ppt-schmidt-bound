import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Ordered product angle coordinates for the d=4 incidence argument. -/
namespace PPT.Four.AngularCoordinates

open Fin
noncomputable section

abbrev Factor (n : Nat) := (Fin n → ℝ) × (Fin (n+1) → ℝ)
abbrev Parameters := Factor 3 × Factor 3 × Factor 2
abbrev Slots (n : Nat) := Sum (Fin n) (Fin (n+1))
abbrev ModelIndex := Slots 3 ⊕ Slots 3 ⊕ Slots 2
abbrev E := Fin 19 → ℝ

/-- Each sphere is ordered phase0, radial0, phase1, radial1, … .
Even slots are phases, so this is not the radial-first permutation. -/
def factorIndex (n : Nat) : Slots n ≃ Fin (2*n+1) :=
  Equiv.ofBijective
    (Sum.elim (fun i => ⟨2*i.val+1,by omega⟩)
      (fun j => ⟨2*j.val,by omega⟩)) (by
    constructor
    · intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          congr 1
          have h := congrArg Fin.val hab
          change 2*i.val+1=2*j.val+1 at h
          exact Fin.ext (by omega)
        | inr j =>
          have h := congrArg Fin.val hab
          change 2*i.val+1=2*j.val at h
          omega
      | inr i =>
        cases b with
        | inl j =>
          have h := congrArg Fin.val hab
          change 2*i.val=2*j.val+1 at h
          omega
        | inr j =>
          congr 1
          have h := congrArg Fin.val hab
          change 2*i.val=2*j.val at h
          exact Fin.ext (by omega)
    · intro j
      by_cases h : j.val % 2 = 0
      · exact ⟨Sum.inr ⟨j.val/2, by omega⟩,Fin.ext (by change 2*(j.val/2)=j.val; omega)⟩
      · exact ⟨Sum.inl ⟨j.val/2, by omega⟩,Fin.ext (by change 2*(j.val/2)+1=j.val; omega)⟩)

def index : ModelIndex ≃ Fin 19 :=
  (Equiv.sumCongr (factorIndex 3) (Equiv.sumCongr (factorIndex 3) (factorIndex 2))).trans
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

def leftR (i : Fin 3) : Fin 19 := index (Sum.inl (Sum.inl i))
def leftP (i : Fin 4) : Fin 19 := index (Sum.inl (Sum.inr i))
def midR (i : Fin 3) : Fin 19 := index (Sum.inr (Sum.inl (Sum.inl i)))
def midP (i : Fin 4) : Fin 19 := index (Sum.inr (Sum.inl (Sum.inr i)))
def rightR (i : Fin 2) : Fin 19 := index (Sum.inr (Sum.inr (Sum.inl i)))
def rightP (i : Fin 3) : Fin 19 := index (Sum.inr (Sum.inr (Sum.inr i)))

@[simp] theorem leftR_val (i : Fin 3) : (leftR i).val = 2*i.val+1 := rfl
@[simp] theorem leftP_val (i : Fin 4) : (leftP i).val = 2*i.val := rfl
@[simp] theorem midR_val (i : Fin 3) : (midR i).val = 7+(2*i.val+1) := rfl
@[simp] theorem midP_val (i : Fin 4) : (midP i).val = 7+2*i.val := rfl
@[simp] theorem rightR_val (i : Fin 2) : (rightR i).val = 7+(7+(2*i.val+1)) := rfl
@[simp] theorem rightP_val (i : Fin 3) : (rightP i).val = 7+(7+2*i.val) := rfl

private def breakIndices : (ModelIndex → ℝ) ≃ Parameters :=
  (Equiv.sumPiEquivProdPi (fun _ => ℝ)).trans
    (Equiv.prodCongr (Equiv.sumPiEquivProdPi (fun _ => ℝ))
      ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).trans
        (Equiv.prodCongr (Equiv.sumPiEquivProdPi (fun _ => ℝ))
          (Equiv.sumPiEquivProdPi (fun _ => ℝ)))))

def chartEquiv : E ≃ Parameters :=
  (Equiv.arrowCongr index.symm (Equiv.refl ℝ)).trans breakIndices

def chartLinear : E ≃ₗ[ℝ] Parameters where
  toEquiv := chartEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- This chart is merely the ordered linear coordinate map, not a local chart
on the sphere; both endpoints of every integration box are admitted. -/
def chart : E ≃L[ℝ] Parameters := chartLinear.toContinuousLinearEquiv

@[simp] theorem chart_left_radius (x : E) (i : Fin 3) : (chart x).1.1 i = x (leftR i) := rfl
@[simp] theorem chart_left_phase (x : E) (i : Fin 4) : (chart x).1.2 i = x (leftP i) := rfl
@[simp] theorem chart_mid_radius (x : E) (i : Fin 3) : (chart x).2.1.1 i = x (midR i) := rfl
@[simp] theorem chart_mid_phase (x : E) (i : Fin 4) : (chart x).2.1.2 i = x (midP i) := rfl
@[simp] theorem chart_right_radius (x : E) (i : Fin 2) : (chart x).2.2.1 i = x (rightR i) := rfl
@[simp] theorem chart_right_phase (x : E) (i : Fin 3) : (chart x).2.2.2 i = x (rightP i) := rfl

private def slotBound {n : Nat} : Slots n → ℝ := Sum.elim (fun _ => Real.pi/2) (fun _ => 2*Real.pi)
def upper (j : Fin 19) : ℝ := Sum.elim slotBound (Sum.elim slotBound slotBound) (index.symm j)
def lower : E := 0

@[simp] theorem upper_left_radius (i : Fin 3) : upper (leftR i) = Real.pi/2 := by simp [upper,leftR,slotBound]
@[simp] theorem upper_left_phase (i : Fin 4) : upper (leftP i) = 2*Real.pi := by simp [upper,leftP,slotBound]
@[simp] theorem upper_mid_radius (i : Fin 3) : upper (midR i) = Real.pi/2 := by simp [upper,midR,slotBound]
@[simp] theorem upper_mid_phase (i : Fin 4) : upper (midP i) = 2*Real.pi := by simp [upper,midP,slotBound]
@[simp] theorem upper_right_radius (i : Fin 2) : upper (rightR i) = Real.pi/2 := by simp [upper,rightR,slotBound]
@[simp] theorem upper_right_phase (i : Fin 3) : upper (rightP i) = 2*Real.pi := by simp [upper,rightP,slotBound]

theorem lower_lt_upper (j : Fin 19) : lower j < upper j := by
  obtain ⟨a,rfl⟩ := index.surjective j
  rcases a with (i|i) | ((i|i)|(i|i)) <;>
    simp [lower,upper,slotBound,Real.pi_pos]

/-- The box's oriented basis, in the same order as the Jacobian rows. -/
def coordDirection (j : Fin 19) : Parameters := chart (Pi.single j 1)

end
end PPT.Four.AngularCoordinates

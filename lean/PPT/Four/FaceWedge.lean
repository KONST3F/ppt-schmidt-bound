import PPT.Four.ExteriorFTC

/-! Tangential restriction of exterior coefficients, preserving face evaluation. -/
namespace PPT.Four.FaceWedge

open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC
noncomputable section

variable {n : ℕ}
local notation "Eₙ" => (Fin (n+1) → ℝ)
local notation "Lₙ" => (Module.Dual ℝ Eₙ)

/-- Delete the normal component to face i in the ordinary box chart. -/
def tangentProject (i : Fin (n+1)) : Eₙ →ₗ[ℝ] Eₙ where
  toFun := fun v j => if j=i then 0 else v j
  map_add' v w := by
    funext j
    by_cases h : j=i <;> simp [h]
  map_smul' c v := by
    funext j
    by_cases h : j=i <;> simp [h]

@[simp] theorem tangentProject_apply (i : Fin (n+1)) (v : Eₙ) (j : Fin (n+1)) :
    tangentProject i v j = if j=i then 0 else v j := rfl

theorem tangentProject_axis (i j : Fin (n+1)) (hj : j≠i) :
    tangentProject i (axis j) = axis j := by
  funext k
  by_cases hk : k=i
  · subst k
    simp [axis,hj]
  · simp [hk]

@[simp] theorem tangentProject_normal (i : Fin (n+1)) : tangentProject i (axis i) = 0 := by
  funext j
  by_cases hj : j=i
  · simp [hj]
  · simp [axis,hj]

def pullTangent (i : Fin (n+1)) : Lₙ →ₗ[ℝ] Lₙ where
  toFun := fun l => l.comp (tangentProject i)
  map_add' l m := by ext v; rfl
  map_smul' c l := by ext v; rfl

@[simp] theorem pullTangent_apply (i : Fin (n+1)) (l : Lₙ) (v : Eₙ) :
    pullTangent i l v = l (tangentProject i v) := rfl

def faceRestrict (i : Fin (n+1)) : Wedge Lₙ →ₐ[ℝ] Wedge Lₙ :=
  ExteriorAlgebra.map (pullTangent i)

@[simp] theorem faceRestrict_ι (i : Fin (n+1)) (l : Lₙ) :
    faceRestrict i (ExteriorAlgebra.ι ℝ l) = ExteriorAlgebra.ι ℝ (pullTangent i l) :=
  ExteriorAlgebra.map_apply_ι _ _

theorem evalWedge_faceRestrict {m : ℕ} (i : Fin (n+1)) (v : Fin m → Eₙ) (w : Wedge Lₙ) :
    evalWedge v (faceRestrict i w) = evalWedge (tangentProject i ∘ v) w := by
  have he : (evalWedge v).comp (faceRestrict i).toLinearMap =
      evalWedge (tangentProject i ∘ v) := by
    apply ExteriorAlgebra.lhom_ext
    intro k
    ext z : 1
    simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
      faceRestrict,ExteriorAlgebra.map_apply_ιMulti]
    by_cases hk : m=k
    · subst k
      simp only [evalWedge_same]
      rfl
    · rw [evalWedge_other _ hk,evalWedge_other _ hk]
  exact DFunLike.congr_fun he w

theorem evalWedge_faceRestrict_preserves (i : Fin (n+1)) (w : Wedge Lₙ) :
    evalWedge (axis ∘ i.succAbove) (faceRestrict i w) = evalWedge (axis ∘ i.succAbove) w := by
  rw [evalWedge_faceRestrict]
  rw [show tangentProject i ∘ (axis ∘ i.succAbove) = axis ∘ i.succAbove from
    funext (fun j => tangentProject_axis i _ (Fin.succAbove_ne i j))]

end
end PPT.Four.FaceWedge


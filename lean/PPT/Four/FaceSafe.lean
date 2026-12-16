import PPT.Four.FaceWedge

/-! A dormant tangent coordinate is enough to kill normal-face flux. -/
namespace PPT.Four.FaceSafe

open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.FaceWedge
open scoped TensorProduct
noncomputable section

set_option synthInstance.maxHeartbeats 100000

variable {n : ℕ}
local notation "Eₙ" => (Fin (n+1) → ℝ)
local notation "Lₙ" => (Module.Dual ℝ Eₙ)
local notation "Fₙ" => (Form Eₙ Lₙ)

theorem evalWedge_eq_zero_of_coord {m : ℕ} (v : Fin m → Eₙ) (j : Fin m)
    (hj : v j = 0) (w : Wedge Lₙ) : evalWedge v w = 0 := by
  have he : evalWedge v = 0 := by
    apply ExteriorAlgebra.lhom_ext
    intro k
    ext z : 1
    simp only [LinearMap.compAlternatingMap_apply,LinearMap.zero_apply]
    by_cases hk : m=k
    · subst k
      rw [evalWedge_same]
      exact Matrix.det_eq_zero_of_row_eq_zero j (fun l => by simp [hj])
    · exact evalWedge_other _ hk _
  rw [he,LinearMap.zero_apply]

/-- Pull back a form to the normal face at a point in the full coordinate chart. -/
def faceValue (i : Fin (n+1)) (p : Eₙ) : Fₙ →ₐ[ℝ] Wedge Lₙ :=
  (faceRestrict i).comp (evalAt Eₙ Lₙ p)

/-- The normal restriction is unchanged by deleting dormant coordinate k as well. -/
def Safe (i k : Fin (n+1)) (p : Eₙ) (ω : Fₙ) : Prop :=
  faceRestrict k (faceValue i p ω) = faceValue i p ω

theorem scalarFlux_zero {i k : Fin (n+1)} (hki : k≠i) {p : Eₙ} {ω : Fₙ}
    (hω : Safe i k p ω) : scalarFlux ω p i = 0 := by
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hki
  rw [scalarFlux,scalarFace]
  change (-1:ℝ)^i.val * (pairSmooth Eₙ Lₙ (evalWedge (axis ∘ i.succAbove)) ω).val p = 0
  rw [pairSmooth_eval,←evalWedge_faceRestrict_preserves i]
  change (-1:ℝ)^i.val * evalWedge (axis ∘ i.succAbove) (faceValue i p ω) = 0
  rw [← hω, evalWedge_faceRestrict]
  rw [evalWedge_eq_zero_of_coord _ j (by
    simp only [Function.comp_apply,hj,tangentProject_normal]),mul_zero]

theorem Safe.of_faceValue_zero {i k : Fin (n+1)} {p : Eₙ} {ω : Fₙ}
    (h : faceValue i p ω = 0) : Safe i k p ω := by
  simp [Safe,h]

theorem Safe.zero (i k : Fin (n+1)) (p : Eₙ) : Safe i k p 0 :=
  Safe.of_faceValue_zero (map_zero _)

theorem Safe.add {i k : Fin (n+1)} {p : Eₙ} {ω η : Fₙ}
    (hω : Safe i k p ω) (hη : Safe i k p η) : Safe i k p (ω+η) := by
  simp only [Safe] at hω hη ⊢
  simp only [map_add,hω,hη]

theorem Safe.neg {i k : Fin (n+1)} {p : Eₙ} {ω : Fₙ}
    (hω : Safe i k p ω) : Safe i k p (-ω) := by
  simp only [Safe] at hω ⊢
  rw [← neg_one_smul ℝ ω]
  simp only [map_smul,hω]

theorem Safe.sub {i k : Fin (n+1)} {p : Eₙ} {ω η : Fₙ}
    (hω : Safe i k p ω) (hη : Safe i k p η) : Safe i k p (ω-η) := by
  rw [sub_eq_add_neg]
  exact hω.add hη.neg

theorem Safe.mul {i k : Fin (n+1)} {p : Eₙ} {ω η : Fₙ}
    (hω : Safe i k p ω) (hη : Safe i k p η) : Safe i k p (ω*η) := by
  simp only [Safe] at hω hη ⊢
  simp only [map_mul,hω,hη]

theorem Safe.smul {i k : Fin (n+1)} {p : Eₙ} {ω : Fₙ}
    (c : ℝ) (hω : Safe i k p ω) : Safe i k p (c • ω) := by
  simp only [Safe] at hω ⊢
  simp only [map_smul,hω]

theorem Safe.sum {J : Type*} {i k : Fin (n+1)} {p : Eₙ} {f : J → Fₙ} {s : Finset J}
    (h : ∀ j ∈ s, Safe i k p (f j)) : Safe i k p (∑ j ∈ s, f j) := by
  simp only [Safe,map_sum]
  exact Finset.sum_congr rfl h

theorem faceValue_scalar (i : Fin (n+1)) (p : Eₙ) (f : Smooth Eₙ) :
    faceValue i p (ofScalar Eₙ Lₙ f) = algebraMap ℝ (Wedge Lₙ) (f.val p) := by
  change faceRestrict i (evalAt Eₙ Lₙ p (f ⊗ₜ[ℝ] 1)) = _
  rw [evalAt_tmul,map_smul,map_one,Algebra.algebraMap_eq_smul_one]

theorem Safe.scalar (i k : Fin (n+1)) (p : Eₙ) (f : Smooth Eₙ) :
    Safe i k p (ofScalar Eₙ Lₙ f) := by
  rw [Safe,faceValue_scalar,AlgHom.commutes]

theorem faceValue_oneForm (i : Fin (n+1)) (p : Eₙ) (l : Lₙ) :
    faceValue i p (oneForm Eₙ Lₙ l) = ExteriorAlgebra.ι ℝ (pullTangent i l) := by
  simp [faceValue,oneForm]

theorem faceValue_ofScalar_mul_of_zero (i : Fin (n+1)) (p : Eₙ) (f : Smooth Eₙ)
    (h0 : f.val p = 0) (ω : Fₙ) : faceValue i p (ofScalar Eₙ Lₙ f * ω) = 0 := by
  rw [map_mul,faceValue_scalar,h0,map_zero,zero_mul]

theorem pullTangent_coord_ne (i j : Fin (n+1)) (h : j≠i) :
    pullTangent i (coord j) = coord j := by
  ext v
  simp [coord,h]

@[simp] theorem pullTangent_coord_self (i : Fin (n+1)) :
    pullTangent i (coord i) = 0 := by
  ext v
  simp [coord]

theorem Safe.coord_form (i k j : Fin (n+1)) (p : Eₙ) (h : j≠k) :
    Safe i k p (oneForm Eₙ Lₙ (coord j)) := by
  rw [Safe,faceValue_oneForm]
  by_cases hji : j=i
  · subst j
    simp
  · rw [pullTangent_coord_ne i j hji,faceRestrict_ι,pullTangent_coord_ne k j h]

theorem safe_weighted_coord (i k j : Fin (n+1)) (p : Eₙ) (f : Smooth Eₙ)
    (h : j≠k ∨ f.val p=0) :
    Safe i k p (ofScalar Eₙ Lₙ f * oneForm Eₙ Lₙ (coord j)) := by
  rcases h with hj|hf
  · exact (Safe.scalar i k p f).mul (Safe.coord_form i k j p hj)
  · exact Safe.of_faceValue_zero (faceValue_ofScalar_mul_of_zero i p f hf _)

/-- Boundary support of the derivative of a weighted coordinate 1-form. -/
theorem safe_D_weighted_coord (i k j : Fin (n+1)) (p : Eₙ) (f : Smooth Eₙ)
    (hj : j≠k ∨ ∀ l≠i, fderiv ℝ f.val p (axis l)=0)
    (hk : fderiv ℝ f.val p (axis k)=0) :
    Safe i k p
      (extD Eₙ Lₙ axis coord (ofScalar Eₙ Lₙ f * oneForm Eₙ Lₙ (coord j))) := by
  rw [extD_apply]
  apply Safe.sum
  intro l _
  simp only [dir_mul,dir_ofScalar,dir_oneForm,mul_zero,add_zero]
  by_cases hli : l=i
  · subst l
    apply Safe.of_faceValue_zero
    rw [map_mul,faceValue_oneForm,pullTangent_coord_self,map_zero,zero_mul]
  · by_cases hlk : l=k
    · subst l
      apply Safe.of_faceValue_zero
      rw [map_mul,faceValue_ofScalar_mul_of_zero i p (dirF Eₙ (axis k) f) hk _,mul_zero]
    · apply (Safe.coord_form i k l p hlk).mul
      apply safe_weighted_coord
      rcases hj with hj|hj
      · exact Or.inl hj
      · exact Or.inr (hj l hli)

end
end PPT.Four.FaceSafe


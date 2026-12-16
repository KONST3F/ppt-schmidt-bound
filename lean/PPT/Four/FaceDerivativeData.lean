import PPT.Four.FaceCoordinateData
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Derivative and uniform face information for the finite-box flux argument. -/
namespace PPT.Four.FaceCoordinateData

open AngularCoordinates Angles PolarIncidence
noncomputable section

section Derivatives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fderiv_axis_zero_of_constant (f : E → V) (x : E) (k : Fin 19)
    (hf : DifferentiableAt ℝ f x)
    (h : ∀ s : ℝ, f (translate x k s) = f x) :
    fderiv ℝ f x (Pi.single k 1) = 0 := by
  let v : E := Pi.single k 1
  have ht : HasDerivAt (fun s : ℝ => translate x k s) v 0 := by
    have hh := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v)
    change HasDerivAt (fun s : ℝ => x+s • v) v 0
    simpa only [zero_add,one_smul] using (show HasDerivAt (fun s : ℝ => x+s • v) (0+(1:ℝ) • v) 0 from hh)
  have he : x=translate x k 0 := by simp [translate]
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ht he
  change HasDerivAt (fun s => f (translate x k s)) (fderiv ℝ f x v) 0 at hd
  rw [funext h] at hd
  simpa only [deriv_const] using hd.deriv.symm

/-- Global translation symmetry of a differentiable field gives the same
Fréchet derivative, in all directions, at the translated point. -/
theorem fderiv_periodic (f : E → V) (j : Fin 19) (s : ℝ)
    (h : ∀ x : E, f (translate x j s) = f x) (x : E)
    (hf : DifferentiableAt ℝ f (translate x j s)) :
    fderiv ℝ f (translate x j s) = fderiv ℝ f x := by
  let v := s • Pi.single j (1:ℝ)
  have ht : HasFDerivAt (fun y : E => translate y j s) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const v
  have hh := hf.hasFDerivAt.comp x ht
  have he := hh.fderiv
  change fderiv ℝ (fun y => f (translate y j s)) x = _ at he
  rw [funext h,ContinuousLinearMap.comp_id] at he
  exact he.symm

/-- Vanishing on a single radial hyperplane forces all tangential coordinate
derivatives to vanish on that face. -/
theorem fderiv_tangent_zero_of_face (f : E → V) (x : E) {j k : Fin 19} (hkj : k≠j)
    (hf : DifferentiableAt ℝ f x)
    (h : ∀ y : E, y j = x j → f y=0) :
    fderiv ℝ f x (Pi.single k 1) = 0 := by
  apply fderiv_axis_zero_of_constant f x k hf
  intro s
  rw [h _ (by simp [Ne.symm hkj]),h x rfl]

end Derivatives

/-- One dormant phase is fixed for the entire lower face, independently of x. -/
theorem radial_lower_uniform {j : Fin 19} (hj : IsRadial j) :
    ∃ k, IsPhase k ∧ k≠j ∧ ∀ x : E, x j=lower j → weightAt x k=0 := by
  cases hj with
  | left i =>
    refine ⟨leftP i.succ,.left _,by simp [leftP,leftR],?_⟩
    intro x hx
    have hf : x (leftR i)=0 := hx
    rw [weightAt_left,← polar_sq_norm _ (chart x).1.2,dormant_phase_zero_face _ i (by simpa) _]
    simp
  | middle i =>
    refine ⟨midP i.succ,.middle _,by simp [midP,midR],?_⟩
    intro x hx
    have hf : x (midR i)=0 := hx
    rw [weightAt_middle,← polar_sq_norm _ (chart x).2.1.2,dormant_phase_zero_face _ i (by simpa) _]
    simp
  | right i =>
    refine ⟨rightP i.succ,.right _,by simp [rightP,rightR],?_⟩
    intro x hx
    have hf : x (rightR i)=0 := hx
    rw [weightAt_right,← polar_sq_norm _ (chart x).2.2.2,dormant_phase_zero_face _ i (by simpa) _]
    simp

/-- One dormant phase is fixed for the entire upper face, independently of x. -/
theorem radial_upper_uniform {j : Fin 19} (hj : IsRadial j) :
    ∃ k, IsPhase k ∧ k≠j ∧ ∀ x : E, x j=upper j → weightAt x k=0 := by
  cases hj with
  | left i =>
    refine ⟨leftP i.castSucc,.left _,by simp [leftP,leftR],?_⟩
    intro x hx
    rw [weightAt_left,← polar_sq_norm _ (chart x).1.2,dormant_phase_upper_face _ i (by simpa using hx) _]
    simp
  | middle i =>
    refine ⟨midP i.castSucc,.middle _,by simp [midP,midR],?_⟩
    intro x hx
    rw [weightAt_middle,← polar_sq_norm _ (chart x).2.1.2,dormant_phase_upper_face _ i (by simpa using hx) _]
    simp
  | right i =>
    refine ⟨rightP i.castSucc,.right _,by simp [rightP,rightR],?_⟩
    intro x hx
    rw [weightAt_right,← polar_sq_norm _ (chart x).2.2.2,dormant_phase_upper_face _ i (by simpa using hx) _]
    simp

/-- The paired endpoints in the exact `insertNth` convention used by the
box fundamental theorem of calculus. -/
theorem phase_face_translate {j : Fin 19} (hj : IsPhase j) (u : Fin 18 → ℝ) :
    Fin.insertNth (α:=fun _ => ℝ) j (upper j) u =
      translate (Fin.insertNth (α:=fun _ => ℝ) j (lower j) u) j (2*Real.pi) := by
  have hp : upper j=2*Real.pi := by cases hj <;> simp
  funext k
  by_cases hk : k=j
  · subst k
    simp [hp,lower]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hk
    simp [Fin.succAbove_ne]

theorem phase_face_contents (R : FrameMat) {j : Fin 19} (hj : IsPhase j) (u : Fin 18 → ℝ) :
    let lo : E := Fin.insertNth (α:=fun _ => ℝ) j (lower j) u
    let hi : E := Fin.insertNth (α:=fun _ => ℝ) j (upper j) u
    sectionValue R (chart hi) = sectionValue R (chart lo) ∧ weightAt hi=weightAt lo := by
  dsimp only
  rw [phase_face_translate hj u]
  exact phase_translate R _ hj

end
end PPT.Four.FaceCoordinateData


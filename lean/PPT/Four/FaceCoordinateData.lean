import PPT.Four.AngularCoordinates
import PPT.Four.PolarIncidence

/-! Paired face data for the exact ordered angular chart of the d=4 proof. -/
namespace PPT.Four.FaceCoordinateData

open AngularCoordinates Angles PolarIncidence
noncomputable section

/-- Axis translations use the actual ordered coordinate index. -/
def translate (x : E) (j : Fin 19) (s : ℝ) : E := x+s • Pi.single j 1

@[simp] theorem translate_apply (x : E) (j i : Fin 19) (s : ℝ) :
    translate x j s i = x i+(if i=j then s else 0) := by
  by_cases h : i=j
  · subst i
    simp [translate]
  · simp [translate,h]

inductive IsPhase : Fin 19 → Prop
  | left (i : Fin 4) : IsPhase (leftP i)
  | middle (i : Fin 4) : IsPhase (midP i)
  | right (i : Fin 3) : IsPhase (rightP i)

inductive IsRadial : Fin 19 → Prop
  | left (i : Fin 3) : IsRadial (leftR i)
  | middle (i : Fin 3) : IsRadial (midR i)
  | right (i : Fin 2) : IsRadial (rightR i)

theorem index_is_phase_or_radial (j : Fin 19) : IsPhase j ∨ IsRadial j := by
  obtain ⟨i,rfl⟩ := index.surjective j
  rcases i with (i|i) | ((i|i)|(i|i))
  · exact .inr (.left i)
  · exact .inl (.left i)
  · exact .inr (.middle i)
  · exact .inl (.middle i)
  · exact .inr (.right i)
  · exact .inl (.right i)

private def factorWeight {n : Nat} (t : Fin n → ℝ) : Slots n → ℝ :=
  Sum.elim (fun _ => 0) (fun i => (amp t i)^2)

/-- The three phase weight rows in the flattened order (zero in radial slots). -/
def weightAt (x : E) (j : Fin 19) : ℝ :=
  let p := chart x
  Sum.elim (factorWeight p.1.1) (Sum.elim (factorWeight p.2.1.1)
    (factorWeight p.2.2.1)) (index.symm j)

@[simp] theorem weightAt_left (x : E) (i : Fin 4) : weightAt x (leftP i)=(amp (chart x).1.1 i)^2 := by
  simp [weightAt,leftP,factorWeight]
@[simp] theorem weightAt_middle (x : E) (i : Fin 4) : weightAt x (midP i)=(amp (chart x).2.1.1 i)^2 := by
  simp [weightAt,midP,factorWeight]
@[simp] theorem weightAt_right (x : E) (i : Fin 3) : weightAt x (rightP i)=(amp (chart x).2.2.1 i)^2 := by
  simp [weightAt,rightP,factorWeight]

/-- Every radial coordinate is unchanged by a translation along a phase axis. -/
theorem radial_fixed (x : E) {j : Fin 19} (hj : IsPhase j) (s : ℝ) :
    (chart (translate x j s)).1.1=(chart x).1.1 ∧
    (chart (translate x j s)).2.1.1=(chart x).2.1.1 ∧
    (chart (translate x j s)).2.2.1=(chart x).2.2.1 := by
  cases hj <;> refine ⟨?_,?_,?_⟩ <;> funext i <;>
    simp [leftR,leftP,midR,midP,rightR,rightP]

theorem phase_weight_fixed (x : E) {j : Fin 19} (hj : IsPhase j) (s : ℝ) :
    weightAt (translate x j s) = weightAt x := by
  obtain ⟨h0,h1,h2⟩ := radial_fixed x hj s
  funext k
  dsimp only [weightAt]
  rw [h0,h1,h2]

private theorem sections_eq (R : FrameMat) {p q : PolarIncidence.Parameters}
    (h0 : polar p.1.1 p.1.2 = polar q.1.1 q.1.2)
    (h1 : polar p.2.1.1 p.2.1.2 = polar q.2.1.1 q.2.1.2)
    (h2 : polar p.2.2.1 p.2.2.2 = polar q.2.2.1 q.2.2.2) :
    sectionValue R p = sectionValue R q := by
  have hu : uCoords p = uCoords q := by
    funext a i
    cases a <;> simp [uCoords,h0,h1]
  have hw : wCoords p = wCoords q := by
    funext i
    cases i <;> simp [wCoords,h2]
  funext a
  unfold sectionValue
  rw [hu,hw]

private theorem polar_period_offsets {n : Nat} (t : Fin n → ℝ) (φ : Fin (n+1) → ℝ)
    (p : Fin (n+1) → Prop) [DecidablePred p] :
    polar t (fun i => φ i+(if p i then 2*Real.pi else 0)) = polar t φ := by
  funext i
  by_cases hi : p i
  · simp [polar,hi,phase_period]
  · simp [polar,hi]

private theorem polar_zero_offsets {n : Nat} (t : Fin n → ℝ) (φ : Fin (n+1) → ℝ)
    (p : Fin (n+1) → Prop) [DecidablePred p] (h : ∀ i, p i → amp t i=0) (s : ℝ) :
    polar t (fun i => φ i+(if p i then s else 0)) = polar t φ := by
  funext i
  by_cases hi : p i
  · simp [polar,hi,h i hi]
  · simp [polar,hi]

/-- Translation through one full period at any phase index preserves all
eight complex section entries and every real phase coefficient. -/
theorem phase_translate (R : FrameMat) (x : E) {j : Fin 19} (hj : IsPhase j) :
    sectionValue R (chart (translate x j (2*Real.pi))) = sectionValue R (chart x) ∧
    weightAt (translate x j (2*Real.pi)) = weightAt x := by
  refine ⟨?_,phase_weight_fixed x hj _⟩
  obtain ⟨h0,h1,h2⟩ := radial_fixed x hj (2*Real.pi)
  apply sections_eq R
  · rw [h0,show (chart (translate x j (2*Real.pi))).1.2 =
      (fun i => (chart x).1.2 i+(if leftP i=j then 2*Real.pi else 0)) by funext i; simp]
    exact polar_period_offsets _ _ _
  · rw [h1,show (chart (translate x j (2*Real.pi))).2.1.2 =
      (fun i => (chart x).2.1.2 i+(if midP i=j then 2*Real.pi else 0)) by funext i; simp]
    exact polar_period_offsets _ _ _
  · rw [h2,show (chart (translate x j (2*Real.pi))).2.2.2 =
      (fun i => (chart x).2.2.2 i+(if rightP i=j then 2*Real.pi else 0)) by funext i; simp]
    exact polar_period_offsets _ _ _

/-- The extra unused phase on a radial face can be shifted by any real
amount, not just by one period. -/
theorem dormant_translate (R : FrameMat) (x : E) {j : Fin 19} (hj : IsPhase j)
    (hz : weightAt x j=0) (s : ℝ) :
    sectionValue R (chart (translate x j s)) = sectionValue R (chart x) ∧
    weightAt (translate x j s) = weightAt x := by
  refine ⟨?_,phase_weight_fixed x hj s⟩
  obtain ⟨h0,h1,h2⟩ := radial_fixed x hj s
  apply sections_eq R
  · rw [h0,show (chart (translate x j s)).1.2 =
      (fun i => (chart x).1.2 i+(if leftP i=j then s else 0)) by funext i; simp]
    apply polar_zero_offsets
    intro i hi
    have hh := hz
    rw [← hi,weightAt_left] at hh
    exact sq_eq_zero_iff.mp hh
  · rw [h1,show (chart (translate x j s)).2.1.2 =
      (fun i => (chart x).2.1.2 i+(if midP i=j then s else 0)) by funext i; simp]
    apply polar_zero_offsets
    intro i hi
    have hh := hz
    rw [← hi,weightAt_middle] at hh
    exact sq_eq_zero_iff.mp hh
  · rw [h2,show (chart (translate x j s)).2.2.2 =
      (fun i => (chart x).2.2.2 i+(if rightP i=j then s else 0)) by funext i; simp]
    apply polar_zero_offsets
    intro i hi
    have hh := hz
    rw [← hi,weightAt_right] at hh
    exact sq_eq_zero_iff.mp hh

def DormantFace (R : FrameMat) (x : E) (j : Fin 19) : Prop :=
  ∃ k, IsPhase k ∧ k≠j ∧ weightAt x k=0 ∧
    ∀ s : ℝ, sectionValue R (chart (translate x k s)) = sectionValue R (chart x) ∧
      weightAt (translate x k s) = weightAt x

private theorem presence_of_dormant (R : FrameMat) {x : E} {j k : Fin 19}
    (hk : IsPhase k) (hkj : k≠j) (hz : weightAt x k=0) : DormantFace R x j :=
  ⟨k,hk,hkj,hz,fun s => dormant_translate R x hk hz s⟩

theorem radial_lower_face (R : FrameMat) (x : E) {j : Fin 19} (hj : IsRadial j)
    (hx : x j=lower j) : DormantFace R x j := by
  have hf : x j=0 := hx
  cases hj with
  | left i =>
    apply presence_of_dormant R (k:=leftP i.succ) (.left _) (by simp [leftP,leftR])
    rw [weightAt_left,← polar_sq_norm _ (chart x).1.2,dormant_phase_zero_face _ i (by simpa) _]
    simp
  | middle i =>
    apply presence_of_dormant R (k:=midP i.succ) (.middle _) (by simp [midP,midR])
    rw [weightAt_middle,← polar_sq_norm _ (chart x).2.1.2,dormant_phase_zero_face _ i (by simpa) _]
    simp
  | right i =>
    apply presence_of_dormant R (k:=rightP i.succ) (.right _) (by simp [rightP,rightR])
    rw [weightAt_right,← polar_sq_norm _ (chart x).2.2.2,dormant_phase_zero_face _ i (by simpa) _]
    simp

theorem radial_upper_face (R : FrameMat) (x : E) {j : Fin 19} (hj : IsRadial j)
    (hx : x j=upper j) : DormantFace R x j := by
  cases hj with
  | left i =>
    apply presence_of_dormant R (k:=leftP i.castSucc) (.left _) (by simp [leftP,leftR])
    rw [weightAt_left,← polar_sq_norm _ (chart x).1.2,dormant_phase_upper_face _ i (by simpa using hx) _]
    simp
  | middle i =>
    apply presence_of_dormant R (k:=midP i.castSucc) (.middle _) (by simp [midP,midR])
    rw [weightAt_middle,← polar_sq_norm _ (chart x).2.1.2,dormant_phase_upper_face _ i (by simpa using hx) _]
    simp
  | right i =>
    apply presence_of_dormant R (k:=rightP i.castSucc) (.right _) (by simp [rightP,rightR])
    rw [weightAt_right,← polar_sq_norm _ (chart x).2.2.2,dormant_phase_upper_face _ i (by simpa using hx) _]
    simp

end
end PPT.Four.FaceCoordinateData


import PPT.Concrete.FiveAngular
import PPT.Five.DeterminantTransfer

/-! The determinant certificate receives the actual complex pencil’s three
radius inequalities and the dominating positive trace budget. -/
namespace PPT.Concrete.FiveParameters

open PPT.Inertia
noncomputable section
variable {P : NormalizedPencil 5}

theorem angle_trace_budget5 (S : FiveParameters P) :
    ‖(P.Y 0).trace‖ ≤ Real.sqrt (PPT.Five.m2 S.controls) := by
  have hb : 0<1-S.controls.β := by linarith [S.controls.beta.2]
  have hL := P.t5_lower_norm
  rw [PPT.Concrete.tr_fin] at hL
  have he : ‖(P.Y 0).trace‖^2 = (P.Y 0).trace.re^2+(P.Y 0).trace.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have ht : ‖(P.Y 0).trace‖^2≤PPT.Five.m2 S.controls := by
    unfold PPT.Five.m2
    rw [le_div_iff₀ hb,he,S.beta_eq,S.trace_eq]
    linarith only [hL]
  have hp := (sq_nonneg ‖(P.Y 0).trace‖).trans ht
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hp]
  exact ht

theorem det_price_trace_mono5 {δ r M x y t : ℝ} (hδ : 0≤δ) (hr : 0≤r) (_hM : 0≤M)
    (hx : 0≤x) (hxy : x≤y) (ht : 0<t) :
    PPT.Five.detPrice5 (PPT.Five.detJ5 δ r M x t) ≤
    PPT.Five.detPrice5 (PPT.Five.detJ5 δ r M y t) := by
  unfold PPT.Five.detPrice5 PPT.Five.detJ5
  change (5/3:ℝ)^3*(Real.sqrt (M*(1+11*r*r))+
      (1+14/5*r)*(11/10*δ*Real.sqrt M+2*x/(5*t))^2/3)-(3/5)^2 ≤
    (5/3:ℝ)^3*(Real.sqrt (M*(1+11*r*r))+
      (1+14/5*r)*(11/10*δ*Real.sqrt M+2*y/(5*t))^2/3)-(3/5)^2
  gcongr

def actualDetPrice5 (S : FiveParameters P) : ℝ :=
  let α := 1-S.controls.δ
  let t := Real.sqrt α
  PPT.Five.detPrice5 (PPT.Five.detJ5 S.controls.δ P.r5 (PPT.Finite.moment α t)
    ‖(P.Y 0).trace‖ (Real.sqrt t))

theorem r5_nonneg (P : NormalizedPencil 5) : 0≤P.r5 := by
  change 0≤(1/5:ℝ)*magnitude _
  exact mul_nonneg (by norm_num) (magnitude_laws _).1

theorem determinant_scalar_bound5 (S : FiveParameters P) :
    S.actualDetPrice5 ≤ PPT.Five.detPrice5 (PPT.Five.detJ5 S.controls.δ P.r5
      (PPT.Finite.moment (1-S.controls.δ) (Real.sqrt (1-S.controls.δ)))
      (Real.sqrt (PPT.Five.m2 S.controls)) (Real.sqrt (Real.sqrt (1-S.controls.δ)))) := by
  have ha : 0<1-S.controls.δ := by linarith [S.controls.delta.2]
  have ht : 0<Real.sqrt (1-S.controls.δ) := Real.sqrt_pos.mpr ha
  have hM : 0≤PPT.Finite.moment (1-S.controls.δ) (Real.sqrt (1-S.controls.δ)) := by
    unfold PPT.Finite.moment
    positivity
  unfold actualDetPrice5
  exact det_price_trace_mono5 S.controls.delta.1 (r5_nonneg P) hM (norm_nonneg _)
    (angle_trace_budget5 S) (Real.sqrt_pos.mpr ht)

private theorem det_controls_transport {v w : Nat} (h : v=w) (C : PPT.Five.Controls ℝ v) :
    let D : PPT.Five.Controls ℝ w := h ▸ C
    D.β=C.β ∧ D.δ=C.δ ∧ PPT.Five.m2 D=PPT.Five.m2 C ∧
        PPT.Five.traceResid D=PPT.Five.traceResid C ∧ PPT.Five.oddResid D=PPT.Five.oddResid C := by
  cases h
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem determinant_witness5_of_mixed (S : FiveParameters P) (hv : S.v=1) (z : ℝ)
    (hroom : PPT.Five.room5 (hv ▸ S.controls) z ≤
      2*(S.balanced.mixed S.turn-(3/2)*S.balanced.tail))
    (hmixed : S.balanced.mixed S.turn ≤ S.controls.β*S.actualDetPrice5) :
    PPT.Five.DetWitness5 (hv ▸ S.controls) z P.r5 := by
  let D : PPT.Five.Controls ℝ 1 := hv ▸ S.controls
  obtain ⟨hb,hδ,hm,htr,ho⟩ := det_controls_transport hv S.controls
  change D.β=S.controls.β at hb
  change D.δ=S.controls.δ at hδ
  change PPT.Five.m2 D=PPT.Five.m2 S.controls at hm
  change PPT.Five.traceResid D=PPT.Five.traceResid S.controls at htr
  change PPT.Five.oddResid D=PPT.Five.oddResid S.controls at ho
  have htail : 0≤S.balanced.tail := S.first_angular_data.2.1
  refine ⟨r5_nonneg P,?_,?_,?_,?_⟩
  · rw [htr]
    exact S.radius_trace
  · rw [hδ]
    exact S.radius_spectral
  · rw [ho]
    exact S.radius_odd
  · rw [hb,hδ,hm]
    have hprice := mul_le_mul_of_nonneg_left (S.determinant_scalar_bound5) S.controls.beta.1
    change PPT.Five.room5 D z ≤ _ at hroom
    simp only [show ∀ x : ℝ, PPT.Finite.Roots.root x=Real.sqrt x from fun _=>rfl]
    linarith only [hroom,htail,hmixed,hprice]


end
end PPT.Concrete.FiveParameters

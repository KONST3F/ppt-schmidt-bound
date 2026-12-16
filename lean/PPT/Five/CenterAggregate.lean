
import PPT.Five.CenterCore
import PPT.Five.FirstTransfer

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (Roots smaller ev)
open PPT.Finite.Roots
open PPT.Finite.Geometry
open PPT.Analytic

noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Roots R]

/-- Joint finite family supplied by the common trace-flattening basis.
    Both weighted quantities, not just individual ray bounds, are retained. -/
structure FirstData5 (s : Controls R 1) (z : R) (I : Type w) where
  letters : List I
  w : I → R
  c : I → R
  e : I → R
  t : I → R
  t' : I → R
  H : I → R
  x₀ : R
  x₀sq : x₀^2 = s.x^2
  nonnegative : ∀ j ∈ letters, 0≤w j
  totalW : total letters w = s.β
  traceW : wNorm letters w t t' ≤ (1-s.β)*traceResid s
  traceEach : ∀ j∈letters, sqNorm (t j) (t' j) ≤ trimT5 s*trimT5 s
  chartK : ∀ j∈letters, sqNorm (c j) (e j) ≤ majorK5 s.δ
  chartOdd : ∀ j ∈ letters, ∀ u v : R,
    1+sqNorm u v-(x₀+direction u v (t j) (t' j))^2 ≤
      s.δ+10*sqNorm u v-2*direction u v (c j) (e j)
  avgPressure : room5 s z ≤ 2*total letters (fun j => w j*H j)
  eachEstimate : ∀ i B, primitiveTable i = some B → ∀ ρ U C : R,
    0 < ρ → 10*ρ+s.δ ≤ 1-(ev (frac i):R)*ev (frac i) →
    diskU5 ρ C ≤ U → U ≤ 1/2 →
    (∀ j∈letters, root (sqNorm (c j) (e j))≤C) →
    ∀ j∈letters, H j*(5*ρ)^2 ≤ ((ev B:R)*(s.δ+5*ρ)+5*U*ρ/4)^2 *
      (ρ+sqNorm (c j) (e j)/100)

theorem FirstData5.witness {s : Controls R 1} {z : R} {I : Type w} (F : FirstData5 s z I) :
    ∃ W C, FirstWitness5 s z W C := by
  let L := F.letters
  let w := F.w
  let W := wNorm L w F.c F.e
  let T := trimT5 s
  let α := 1-s.δ
  let Δ := oddResid s
  let A := (1-s.β)*traceResid s
  let C₁ := root (majorK5 s.δ)
  let C₂ := s.x*T + root (Δ*(9+T*T))
  let C := smaller C₁ C₂
  let box : PPT.Finite.Box := rootBox
  have hh : Local s box := ⟨outer .refl,s.initial⟩
  have hW0 : 0≤W := wNorm_nn F.nonnegative _ _
  have hΔ : 0≤Δ := hh.oddResidual.nn
  have hA : 0≤A := hh.cast_b_residue.nn
  have hT : 0≤T := hh.trim_bound5.nn
  have hx := s.realTrace.1
  have hx₀ := F.x₀sq
  have hcen (j : I) (hj : j∈L) :
      sqNorm (F.c j-F.x₀*F.t j) (F.e j-F.x₀*F.t' j) ≤ Δ*(9+sqNorm (F.t j) (F.t' j)) := by
    have H := odd_center5 (F.chartOdd j hj)
    unfold Δ oddResid
    grind
  have HW1 : W≤s.β*majorK5 s.δ := weighted_center F.nonnegative F.totalW F.chartK
  have HW2 : W ≤ (s.x*root A+root (Δ*(9*s.β+A)))^2 :=
    weighted_center5 hx hx₀ hA hΔ F.nonnegative F.totalW F.traceW hcen
  have hC₁ : 0≤C₁ := nn _
  have hC₂ : 0≤C₂ := by
    have h := mul_nonneg hx hT
    have hr := nn (Δ*(9+T*T))
    unfold C₂
    grind
  have hC0 : 0≤C := by unfold C smaller; split <;> grind
  have hC₁B : C ≤ C₁ := by unfold C smaller; split <;> grind
  have hC₂B : C ≤ C₂ := by unfold C smaller; split <;> grind
  have hCC (j : I) (hj : j∈L) : root (sqNorm (F.c j) (F.e j))≤C := by
    have h1 : root (sqNorm (F.c j) (F.e j))≤C₁ :=
      PPT.Finite.root_mono (sqNorm_nn _ _) (F.chartK j hj)
    have h2 : root (sqNorm (F.c j) (F.e j))≤C₂ :=
      point_center5 hx hx₀ hT hΔ (F.traceEach j hj) (hcen j hj)
    unfold C smaller
    split <;> assumption
  refine ⟨W,C,hW0,hC0,⟨HW1,HW2⟩,⟨hC₁B,hC₂B⟩,?_⟩
  intro i B hB ρ U hρ hl hU hUmax
  let M := ((ev B:R)*(s.δ+5*ρ)+5*U*ρ/4)^2
  have hI := F.eachEstimate i B hB ρ U C hρ hl hU hUmax hCC
  have hI' : total L (fun j => w j*F.H j)*(5*ρ)^2 ≤
      M*(s.β*ρ+W/100) := by
    have hβ : total L w=s.β := F.totalW
    have E1 : total L (fun j => w j*ρ)=s.β*ρ := by rw [total_scale_right,hβ]
    have E2 : total L (fun j => (w j*sqNorm (F.c j) (F.e j))*100⁻¹)=W/100 := by
      rw [total_scale_right,Lean.Grind.Field.div_eq_mul_inv]
      rfl
    rw [← E1,← E2,← total_add,← total_scale,← total_scale_right]
    apply total_mono
    intro j hj
    have hG := mul_le_mul_of_nonneg_left (hI j hj) (F.nonnegative j hj)
    unfold M at *
    simp only [Lean.Grind.Field.div_eq_mul_inv] at hG
    change w j*F.H j*(5*ρ)^2 ≤ _ 
    grind
  have H := mul_le_mul_of_nonneg_right F.avgPressure (sq_nonneg (a:=5*ρ))
  unfold diskCost5
  change room5 s z*(5*ρ)^2 ≤ 2*M*(s.β*ρ+W/100)
  grind

#print axioms FirstData5.witness
end
end PPT.Five


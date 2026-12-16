import PPT.Finite.Bridge
import PPT.Analytic.Defect

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open PPT.Analytic

/-- The normalized trace inequality (2), a leading column, and the
row-contraction hypotheses. It is not necessary to specify how (2)
was obtained. The scalar μ is the normalized absolute trace here. -/
def WeightedPencil (ξ c β a μ : R) : Prop :=
  ∃ (I : Type) (i : I) (J : List I) (w : I → R) (G : I → I → R),
    c+2*c*(1-β)*μ^2 ≤ energy (i::J) w G ∧ RowData (i::J) G ∧
    (∀ j ∈ i::J, 0 ≤ w j) ∧ (∀ j ∈ i::J, w j ≤ 1-β) ∧
    w i = 1-β ∧ total J w = β ∧ G i i = (1-ξ+a*ξ)^2

/-- The first-inertia reduction does not need the large-dimension
hypothesis. It suffices that c be nonnegative and x*d = 1. -/
theorem weighted_of_spectrum {d : Nat} {x c β a μ : R} (hdx : (d : R)*x = 1)
    (hc0 : 0 ≤ c) (H : PencilData d x c β a μ) : WeightedPencil x c β a μ := by
  obtain ⟨L,M,I,i,J,w,G,hL,hM,hneg,hT,hE,Hg,hw,hmax,hwi,hβ,hii,hcd⟩ := H
  have he := first_inertia L M hc0 hcd hL hM hneg
  have hs := mul_le_mul_of_nonneg_left he (sq_nonneg (a := x))
  have ht := mul_le_mul_of_nonneg_left hT hc0
  have heq : x^2*(d : R)^2*c = c := by
    have := congrArg (fun z => z^2*c) hdx
    grind
  have hlo : c+2*c*(1-β)*μ^2 ≤ energy (i::J) w G := by grind
  exact ⟨I,i,J,w,G,hlo,Hg,hw,hmax,hwi,hβ,hii⟩

theorem finite_pencil_bounds {x c β a μ : R} (hc0 : 0 ≤ c)
    (H : WeightedPencil x c β a μ) :
    0 ≤ β ∧ c ≤ 1-β ∧ c ≤ (1-β)^2+β^2 ∧
    2*c*(1-β)*μ^2 ≤ surplus x c β a := by
  obtain ⟨I,i,J,w,G,hlo,Hg,hw,hmax,hwi,hβ,hii⟩ := H
  have hw' := fun j (hj : j ∈ J) => hw j (List.mem_cons_of_mem _ hj)
  have hw0 := hw i (by simp)
  have := mul_nonneg (mul_nonneg hc0 hw0) (sq_nonneg (a := μ))
  have he0 : c ≤ energy (i::J) w G := by rw [hwi] at *; grind
  have he1 := energy_le_squares (i::J) w G Hg
  have htotal : total (i::J) w = 1 := by rw [total_cons,hwi,hβ]; grind
  have he2 := weight_squares (i::J) w hw hmax htotal
  have he3 := squares_le_sum_sq J w hw'
  have he4 := energy_refined i J w G Hg hw
  have hhβ := total_nn J hw'
  refine ⟨by grind,by grind,?_,?_⟩
  · rw [total_cons,hwi] at he1
    rw [hβ] at he3
    grind
  · rw [hwi,hβ,hii] at he4
    unfold surplus
    grind

variable [Roots R]
open Roots
variable {d v : Nat} {I : Type w} {L : List I} {z y ε : I → R}

/-- The two sums record the absolute signed count v and absolute real
trace x. They need not have the same sign. -/
def SignData (v : Nat) (x : R) (L : List I) (ε z : I → R) : Prop :=
  (∀ i ∈ L, 0 ≤ z i ∧ (ε i = 1 ∨ ε i = -1)) ∧
  (total L ε = (v:R) ∨ total L ε = -(v:R)) ∧
  (total L (fun i => ε i*z i) = x ∨ total L (fun i => ε i*z i) = -x)

theorem signs_of_list {ξ δ r x : R} (hd : (d:R)*ξ = 1) (hξ : 0 < ξ)
    (hx : 0 ≤ x) (hδ : δ ≤ 1) (hL : DiskData ξ (1-δ) r L z y)
    (he : SignData v x L ε z) :
    (x ≤ if v = 0 then 1 else (d:R)) ∧
    (v:R)-1+root (1-δ) ≤ x ∧ x ≤ (v:R)+1-root (1-δ) := by
  obtain ⟨_,_,hsep⟩ := disk_bounds hξ hL
  obtain ⟨hn,hu,ht,_⟩ := hL
  obtain ⟨he,hv,hs⟩ := he
  have hr := nn (1-δ)
  have hz i (hi : i ∈ L) : z i ≤ 1 := by
    have := hu i hi
    have := sq_nonneg (a := y i)
    exact PPT.Finite.of_sq (by grind) (by grind)
  have hg i (hi : i ∈ L) : root (1-δ) ≤ z i := by
    apply PPT.Finite.of_sq (he i hi).1
    rw [sq _ (by grind)]
    exact hsep i hi
  have hm := real_part_loss hr (sq _ (by grind)) hg hz ht
  have h1 := total_mono L (f := ε) (g := fun i => ε i*z i + (1-z i)) (by
    intro i hi
    have := (he i hi).1
    have := hz i hi
    rcases (he i hi).2 with hsign|hsign <;> rw [hsign] <;> grind)
  have h2 := total_mono L (f := fun i => ε i*z i) (g := fun i => ε i + (1-z i)) (by
    intro i hi
    have := (he i hi).1
    have := hz i hi
    rcases (he i hi).2 with hsign|hsign <;> rw [hsign] <;> grind)
  rw [total_add] at h1 h2
  have hu' := total_mono L (f := fun i => ε i*z i) (g := fun _ => 1) (by
    intro i hi
    have := (he i hi).1
    have := hz i hi
    rcases (he i hi).2 with hsign|hsign <;> rw [hsign] <;> grind)
  have hl' := total_mono L (f := fun _ => -1) (g := fun i => ε i*z i) (by
    intro i hi
    have := (he i hi).1
    have := hz i hi
    rcases (he i hi).2 with hsign|hsign <;> rw [hsign] <;> grind)
  rw [total_const] at hu' hl'
  have hh : (L.length:R) = d := by
    exact le_antisymm ((mul_le_mul_iff_of_pos_right hξ).mp (by grind))
      ((mul_le_mul_iff_of_pos_right hξ).mp (by grind))
  have hv0 := natCast_nonneg (R := R) (a := v)
  constructor
  · split
    · rename_i h0
      rw [h0,Semiring.natCast_zero] at hv
      grind
    · grind
  · grind

/-- The nonnegative trace budget m of (3), before interval rounding. -/
def traceBudget (D β δ : R) :=
  root (surplusAt (ratio D) β (δ/D)*D*D/(2*ratio D*(1-β)))

omit [Roots R] in
theorem reciprocal {D : R} (hD : 6 ≤ D) :
    D*(1/D) = 1 ∧ 0 < 1/D ∧ 6*(1/D) ≤ 1 ∧
    0 < ratio D ∧ ratio D*(1+1/D) = 1-1/D := by
  have he := Field.div_mul_cancel (x := (1:R)) (show D ≠ 0 by grind)
  have he' := Field.div_mul_cancel (x := D-1) (show D+1 ≠ 0 by grind)
  have hp := pos_div (show (0:R) < 1 by grind) (show 0 < D by grind)
  have hm := mul_le_mul_of_nonneg_right hD (show 0 ≤ 1/D by grind)
  have hr := pos_div (show 0 < D-1 by grind) (show 0 < D+1 by grind)
  have h1 := congrArg (fun z => z*(1/D)) he'
  have h2 := congrArg (fun z => z*((D-1)/(D+1))) he
  unfold ratio
  grind

omit [Roots R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem surplus_eq (D β δ : R) :
    surplus (1/D) (ratio D) β (1-δ) = surplusAt (ratio D) β (δ/D) := by
  unfold surplus surplusAt
  grind

theorem scalar_controls {β δ μ : R} (hD : 6 ≤ (d:R))
    (hδ : δ ≤ d) (hp : WeightedPencil (1/(d:R)) (ratio (d:R)) β (1-δ) μ) :
    (0 ≤ β ∧ β ≤ 1/((d:R)-1)) ∧ δ ≤ 1-1/(3*(d:R)) ∧
    μ*d ≤ traceBudget (d:R) β δ ∧
    2*ratio (d:R)*(1-β)*(traceBudget (d:R) β δ)^2 =
      surplusAt (ratio (d:R)) β (δ/d)*d*d := by
  obtain ⟨hd,hx,h6,hc,hc'⟩ := reciprocal hD
  have hc0 : 0 ≤ ratio (d:R) := by grind
  obtain ⟨hβ,hb,hm,hf⟩ := finite_pencil_bounds hc0 hp
  have hs := mul_nonneg (show 0 ≤ 2*ratio (d:R) by grind)
    (show 0 ≤ 1-β by grind)
  have h0 := le_trans (mul_nonneg hs sq_nonneg) hf
  have ht := mul_le_mul_of_nonneg_right hδ (show 0 ≤ 1/(d:R) by grind)
  obtain ⟨hbe,h5,ha⟩ := defect_lower hx h6 hc' hβ hb hm h0 (by grind)
  have hb' : β ≤ 1/((d:R)-1) := by
    rw [le_div (by grind)]
    have := mul_le_mul_of_nonneg_right hbe (show (0:R) ≤ d by grind)
    have := congrArg (fun z => z*β) hd
    grind
  have hδ' : δ ≤ 1-1/(3*(d:R)) := by
    have hu : 1/(3*(d:R)) ≤ 1-δ := by
      rw [div_le (by grind)]
      have := mul_le_mul_of_nonneg_right ha (show (0:R) ≤ d by grind)
      grind
    grind
  have hp' := mul_pos (show 0 < 2*ratio (d:R) by grind) (show 0 < 1-β by grind)
  rw [surplus_eq] at hf
  have hd0 : (0:R) ≤ d := by grind
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hd0) hd0
  have hh' : (μ*d)^2 ≤ surplusAt (ratio (d:R)) β (δ/d)*d*d / (2*ratio (d:R)*(1-β)) := by
    rw [le_div hp']
    grind
  have hr := sq _ (le_trans sq_nonneg hh')
  refine ⟨⟨hβ,hb'⟩,hδ',?_,?_⟩
  · apply PPT.Finite.of_sq (nn _)
    rw [hr]; exact hh'
  · unfold traceBudget
    rw [hr,CommSemiring.mul_comm,Field.div_mul_cancel (by grind)]

/-- Construct the point fed into the finite interval exclusion from
weighted trace data and the signed real parts of the spectrum. -/
theorem controls_of_spectrum {β δ μ x r : R} (hd : 6 ≤ d)
    (hδ : δ ≤ (d:R)) (hx : 0 ≤ x) (hμ : x ≤ μ*d)
    (hp : WeightedPencil (1/(d:R)) (ratio (d:R)) β (1-δ) μ)
    (hL : DiskData (1/(d:R)) (1-δ) r L z y) (he : SignData v x L ε z) :
    ∃ s : Controls R d v, s.β = β ∧ s.δ = δ ∧ s.x = x ∧ s.m = traceBudget (d:R) β δ := by
  have hD := six (R := R) hd
  obtain ⟨hb,hδ',hm,hf⟩ := scalar_controls hD hδ hp
  have hr := pos_div (show (0:R) < 1 by grind) (show (0:R) < 3*d by grind)
  obtain ⟨hdx,hξ,_⟩ := reciprocal hD
  have hl := (disk_bounds hξ hL).1
  obtain ⟨hx',hs⟩ := signs_of_list hdx hξ hx (by grind) hL he
  exact ⟨⟨β,δ,x,traceBudget (d:R) β δ,hb,⟨by grind,hδ'⟩,⟨hx,hx'⟩,
    le_trans hμ hm,hs,by grind⟩,rfl,rfl,rfl,rfl⟩

end
end PPT.Finite

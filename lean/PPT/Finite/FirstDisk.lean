import PPT.Finite.Disk

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev8 ev10 ev11 ev14 ev16 ev32 ev73 ev87 ev100 ev204 ev368 ev739 ev1000

def majorK (D δ : R) := 2*D*δ-δ*δ

theorem k_bound {D δ q : R} (hD : 6 ≤ D) (h : Bound δ q) (hq : q ≤ 1) :
    Bound (majorK D δ) (majorK D q) := by
  obtain ⟨hl,hu⟩ := h
  have := mul_nonneg hl (show 0 ≤ 2*D-δ by grind)
  have := mul_nonneg (show 0 ≤ q-δ by grind) (show 0 ≤ 2*D-δ-q by grind)
  unfold majorK
  constructor <;> grind

variable [Roots R]
open Roots
variable {d v : Nat} {b : Box} {s : Controls R d v}

/-- The odd-dimensional correction only decreases the weighted mean.
It must not be used to reduce the outer radius. -/
def weighted (d : Nat) (β δ m : R) :=
  let D := (d:R)
  let Δ := m*m-(1-δ)
  let w := β*majorK D δ
  if d%2 = 1 then
    smaller w ((m*root ((1-β)*Δ) + root (Δ*((2*D-1)*β+(1-β)*Δ)))^2)
  else w

def weightedQ (d : Nat) (b : Box) :=
  let D := (d:Rat)
  let m := mQ d b
  let Δ := m*m-(1-b.q)
  let w := b.b1*majorK D b.q
  if d%2 = 1 then
    min w ((m*hi ((1-b.b0)*Δ) + hi (Δ*((2*D-1)*b.b1+(1-b.b0)*Δ)))^2)
  else w

def FirstBound (s : Controls R d v) : Prop :=
  let D := (d:R)
  ∀ a ρ : R, 0 < a → a ≤ 7/10 → 0 < ρ → 2*D*ρ+s.δ ≤ 1-a*a →
    room s*(D*ρ)^2 ≤ diskCost D s.δ s.β a ρ
      (root (majorK D s.δ)/(2*D)) (weighted d s.β s.δ s.m/(4*D*D)) (some (1-a*a))

theorem Local.majorK_bound (h : Local s b) :
    Bound (majorK (d:R) s.δ) (ev (majorK (d:Rat) b.q)) := by
  have := h.delta.2.2.2
  simpa [majorK] using k_bound (six (R := R) h.dim) h.parameter (by grind)

theorem Local.weighted_bound (h : Local s b) :
    Bound (weighted d s.β s.δ s.m) (ev (weightedQ d b)) := by
  obtain ⟨h0,h1,h2,h3⟩ := h.beta
  have hD := six (R := R) h.dim
  have hb : Bound s.β (ev b.b1) := ⟨s.beta.1,h2⟩
  have hw := hb.mul h.majorK_bound
  unfold weighted weightedQ
  dsimp only
  by_cases ho : d%2 = 1
  · rw [ite_eq_left ho,ite_eq_left ho,ev_min,ev_mul]
    let Δ := s.m*s.m-(1-s.δ)
    let e := mQ d b*mQ d b-(1-b.q)
    have he : Bound Δ (ev e) := by
      have := s.odd ho h.parity
      have := (h.majorant.2.mul h.majorant.2).le
      have := h.parameter.le
      unfold Δ e
      simp
      constructor <;> grind
    have hc : Bound (1-s.β) (1-ev b.b0) := ⟨by grind,by grind⟩
    have ht : Bound ((1-s.β)*Δ) (ev ((1-b.b0)*e)) := by simpa using hc.mul he
    have hu : Bound (Δ*((2*(d:R)-1)*s.β+(1-s.β)*Δ))
        (ev (e*((2*(d:Rat)-1)*b.b1+(1-b.b0)*e))) := by
      simpa using he.mul (((same (show 0 ≤ 2*(d:R)-1 by grind)).mul hb).add ht)
    rw [ev_pow,ev_add,ev_mul]
    exact hw.min (((h.majorant.2.mul (hi_bound ht)).add (hi_bound hu)).sq)
  · rw [ite_eq_right ho,ite_eq_right ho,ev_mul]
    exact hw

theorem Local.first (h : Local s b) (ht : 0 < tQ b) (hs : FirstBound s) (i : Nat)
    (hc : firstDisk d b.b0 b.b1 b.q (mQ d b) (1-b.q) (budgetQ d v b) i = true) :
    False := by
  have hD := six (R := R) h.dim
  let D := (d:Rat)
  let a := (i:Rat)/100
  let L := 1-a*a
  let ρ := (L-b.q)/(2*D)
  let ofQ := hi (majorK D b.q)/(2*D)
  let wQ := weightedQ d b / (4*D*D)
  have hd : (decide (b.q < L) && disk D b.q b.b1 (budgetQ d v b) a ρ ofQ wQ (some L)) = true := hc
  rw [Bool.and_eq_true,decide_eq_true_eq] at hd
  have hq := h.outer.delta
  have hp := ev_pos (R := R) (show 0 < D by unfold D; have := six (R := Rat) h.dim; grind)
  have hb : Bound s.β (ev b.b1) := ⟨s.beta.1,h.beta.2.2.1⟩
  have ho : Bound (root (majorK (d:R) s.δ)/(2*d)) (ev ofQ) := by
    simpa [ofQ,D] using (hi_bound h.majorK_bound).scale (show 0 < 2*(d:R) by grind)
  have hw : Bound (weighted d s.β s.δ s.m/(4*d*d)) (ev wQ) := by
    have hh := mul_pos (show 0 < 4*(d:R) by grind) (show (0:R) < d by grind)
    simpa [wQ,D] using h.weighted_bound.scale hh
  refine disk_contradiction (by grind) h.parameter hb (h.room_lower ht) ho hw ?_ hd.2 ?_
  · intro l hl
    have := hd.1
    grind
  · intro ha ha' hρ
    have hden : 0 < 2*(d:R) := by grind
    have he : (ev ρ:R) * (2*d) = 1-ev a*ev a-ev b.q := by
      simp [ρ,D,L]
      exact Field.div_mul_cancel (show 2*(d:R) ≠ 0 by grind)
    have hl := h.parameter.le
    have hh := hs (ev a) (ev ρ) ha ha' hρ (by grind)
    simpa [D,L] using hh

end
end PPT.Finite

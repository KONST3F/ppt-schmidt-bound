import PPT.Finite.Base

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

theorem six {d : Nat} (hd : 6 ≤ d) : (6:R) ≤ d := by
  have := natCast_le_natCast_of_le (R := R) 6 d hd
  grind

/-- Only the outer endpoints are needed: the middle comparisons use
the actual point and are preserved at bisection. -/
structure Outer (b : Box) : Prop where
  beta : 0 ≤ b.b0 ∧ b.b1 ≤ 1/5 ∧ b.b0 ≤ b.b1
  delta : 0 ≤ b.d0 ∧ b.q < 1 ∧ b.d0 ≤ b.q
  x : 0 ≤ b.x0 ∧ b.x0 ≤ b.x1

theorem outer {d v : Nat} {b : Box} (hd : 6 ≤ d) (hb : Descends (initial d v) b) :
    Outer b := by
  induction hb with
  | refl =>
    have h := six (R := Rat) hd
    have hu : 1/((d:Rat)-1) ≤ 1/5 := by rw [div_le (by grind)]; grind
    have hb := pos_div (show (0:Rat) < 1 by grind) (show 0 < (d:Rat)-1 by grind)
    have hq := pos_div (show (0:Rat) < 1 by grind) (show 0 < 3*(d:Rat) by grind)
    have hl : 1/(3*(d:Rat)) ≤ 1 := by rw [div_le (by grind)]; grind
    constructor <;> simp only [initial] <;> grind
  | low a _ ih =>
    obtain ⟨_,_,_⟩ := ih
    cases a <;> constructor <;> simp only [splitBox] <;> grind
  | high a _ ih =>
    obtain ⟨_,_,_⟩ := ih
    cases a <;> constructor <;> simp only [splitBox] <;> grind

def asCut (x : R) : Cut := ⟨fun q => ev q ≤ x, fun q => x ≤ ev q, fun q => by grind⟩

def ratio (D : R) := (D-1)/(D+1)

def surplusAt (c β t : R) := 1-2*β+2*β*β-(1-4*β+3*β*β)*(2*t-t^2)-c

variable [Roots R]
open Roots
/-- Pointwise scalar hypotheses preceding the estimates on the charts.
Here x is the absolute real part of the trace, and m is the trace
budget from (3), which can exceed the modulus of the trace. -/
structure Controls (R : Type u) [Field R] [LE R] [Roots R] (d v : Nat) where
  β : R
  δ : R
  x : R
  m : R
  beta : 0 ≤ β ∧ β ≤ 1/((d:R)-1)
  delta : 0 ≤ δ ∧ δ ≤ 1-1/(3*(d:R))
  realTrace : 0 ≤ x ∧ x ≤ if v = 0 then 1 else (d:R)
  magnitude : x ≤ m
  signs : (v:R)-1+root (1-δ) ≤ x ∧ x ≤ (v:R)+1-root (1-δ)
  traceBound : 2*ratio (d:R)*(1-β)*m^2 ≤
    surplusAt (ratio (d:R)) β (δ/(d:R)) * (d:R) * (d:R)

variable {d v : Nat} (s : Controls R d v)

def Controls.pt : Point := ⟨asCut s.β,asCut s.δ,asCut s.x⟩

theorem Controls.initial : Inside s.pt (initial d v) := by
  unfold Inside pt asCut PPT.Finite.initial
  have := s.beta; have := s.delta; have := s.realTrace
  by_cases hv : v = 0 <;> simp [hv] <;> grind

theorem Controls.odd (hd : d%2 = 1) (hp : v%2 = d%2) : 1-s.δ ≤ s.m*s.m := by
  have hv := natCast_le_natCast_of_le (R := R) 1 v (by omega)
  have := s.signs.1
  have := s.magnitude
  have h1 := le_sq (nn (1-s.δ)) (show root (1-s.δ) ≤ s.m by grind)
  have hd6 := s.delta.2
  have hvd := pos_natCast_of_pos (R := R) d (by omega)
  have := pos_div (show (0:R) < 1 by grind) (show 0 < 3*(d:R) by grind)
  rw [sq _ (by grind)] at h1
  grind

end
end PPT.Finite

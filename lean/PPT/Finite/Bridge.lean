import PPT.Finite.SecondDisk
import PPT.Finite.Determinant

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

variable [Roots R]
variable {d v : Nat} {b : Box} {s : Controls R d v}

/-- All hypotheses refer to the unrounded scalar inequalities, with
no hypotheses about the endpoints, leaf choices, or certificate. -/
structure Obstruction (R : Type u) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [Roots R] (d v : Nat) where
  data : Controls R d v
  det : DeterminantBound data
  first : FirstBound data
  second : SecondBound data

def selected (d v : Nat) (b : Box) : Rule → Bool
  | .impossible => false
  | .det => determinant d b.q b.b1 (mQ d b) (eQ d v b) (tQ b) (MQ b) (budgetQ d v b)
  | .first i => firstDisk d b.b0 b.b1 b.q (mQ d b) (1-b.q) (budgetQ d v b) i
  | .second i j => d == 6 && v == 0 &&
      secondDisk (d:Rat) b.b0 b.b1 b.q (eQ d v b) (yQ d v b) (budgetQ d v b) i j

theorem accepts_eq (d v : Nat) (b : Box) (r : Rule) :
    accepts d v b r =
    if fQ d b < 0 then true else
    if xQ v b > yQ d v b ∨ (d%2 = 1 ∧ mQ d b*mQ d b < 1-b.q) then true else
    decide (0 < tQ b ∧ 0 ≤ eQ d v b ∧ 0 < budgetQ d v b) && selected d v b r := by
  cases b with
  | mk b0 b1 d0 q x0 x1 =>
    have h : 2*d0/(d:Rat) = 2*(d0/(d:Rat)) := Field.mul_div.symm
    unfold accepts
    simp only [h]
    cases r <;> rfl

theorem leaf_exclusion {r : Rule} (o : Obstruction R d v) (h : Local o.data b)
    (hc : accepts d v b r = true) : False := by
  have hf := h.majorant.1
  rw [accepts_eq,ite_eq_right (show ¬fQ d b < 0 by grind),
    ite_eq_right h.feasible,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨ht,_,hr⟩,hp⟩ := hc
  cases r with
  | impossible => contradiction
  | det => exact h.determinant ht hr o.det hp
  | first i => exact h.first ht o.first i hp
  | second i j =>
    simp only [selected,Bool.and_eq_true,beq_iff_eq] at hp
    exact h.second ht o.second hp.1.1 hp.1.2 i j hp.2

theorem covered_exclusion (hd : 6 ≤ d) (hp : v%2 = d%2) (o : Obstruction R d v)
    (hc : Covered d v o.data.pt) : False := by
  obtain ⟨_,_,hb,hi,hr⟩ := hc
  exact leaf_exclusion o ⟨hd,hp,outer hd hb,hi⟩ hr

end
end PPT.Finite

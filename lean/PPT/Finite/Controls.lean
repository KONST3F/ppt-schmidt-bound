import PPT.Finite.Domain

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

theorem surplus_mono {c b β t y : R}
    (_hb : 0 ≤ b) (hbβ : b ≤ β) (hβ : β ≤ 1/5)
    (_ht : 0 ≤ t) (hty : t ≤ y) (hy : y ≤ 1/6) :
    surplusAt c β y ≤ surplusAt c b t := by
  have hc : 0 ≤ 1-4*β+3*β*β := by have := sq_nonneg (a := β); grind
  have h1 := mul_nonneg (show 0 ≤ y-t by grind) (show 0 ≤ 2-t-y by grind)
  have h2 := mul_nonneg hc h1
  have h3 := mul_nonneg (show 0 ≤ 4-3*(β+b) by grind)
    (show 0 ≤ 1/3-(2*t-t^2) by have := sq_nonneg (a := t); grind)
  have h4 := mul_nonneg (show 0 ≤ β-b by grind)
    (show 0 ≤ 2-2*(β+b)-(4-3*(β+b))*(2*t-t^2) by grind)
  unfold surplusAt
  grind

/-- Rational quantities at the adverse endpoints. -/
def fQ (d : Nat) (b : Box) := surplusAt (ratio (d:Rat)) b.b0 (b.d0/(d:Rat))
def mQ (d : Nat) (b : Box) :=
  hi (fQ d b * (d:Rat) * (d:Rat) / (2*ratio (d:Rat)*(1-b.b1)))
def tQ (b : Box) := lo (1-b.q)
def xQ (v : Nat) (b : Box) := max b.x0 ((v:Rat)-1+tQ b)
def yQ (d v : Nat) (b : Box) := min (min b.x1 (mQ d b)) ((v:Rat)+1-tQ b)
def eQ (d v : Nat) (b : Box) := mQ d b*mQ d b-xQ v b*xQ v b
def moment (a t : R) := (1+a)/(2*a*t)
def MQ (b : Box) := moment (1-b.q) (tQ b)
def budgetQ (d v : Nat) (b : Box) := budget d v b.b0 b.b1 b.q (tQ b) (1-b.q) (MQ b)

variable [Roots R]
open Roots
variable {d v : Nat} {b : Box} {s : Controls R d v}

structure Local (s : Controls R d v) (b : Box) : Prop where
  dim : 6 ≤ d
  parity : v%2 = d%2
  outer : Outer b
  inside : Inside s.pt b

theorem Local.beta (h : Local s b) :
    (0:R) ≤ ev b.b0 ∧ ev b.b0 ≤ s.β ∧ s.β ≤ ev b.b1 ∧ ev b.b1 ≤ (1:R)/5 :=
  ⟨ev_nonneg h.outer.beta.1,h.inside.1,h.inside.2.1,by
     simpa using ev_le (R := R) h.outer.beta.2.1⟩

theorem Local.delta (h : Local s b) :
    (0:R) ≤ ev b.d0 ∧ ev b.d0 ≤ s.δ ∧ s.δ ≤ ev b.q ∧ ev b.q < (1:R) :=
  ⟨ev_nonneg h.outer.delta.1,h.inside.2.2.1,h.inside.2.2.2.1,by
    simpa using ev_lt (R := R) h.outer.delta.2.1⟩

theorem Local.surplus (h : Local s b) :
    2*ratio (d:R)*(1-s.β)*s.m^2 ≤ ev (fQ d b)*(d:R)*(d:R) := by
  have hD := six (R := R) h.dim
  obtain ⟨h0,h1,h2,h3⟩ := h.beta
  obtain ⟨hd0,hd1,hd2,hd3⟩ := h.delta
  have ht := nn_div hd0 (show (0:R) < d by grind)
  have hl := mono_div hd1 (show (0:R) < d by grind)
  have hu : s.δ/(d:R) ≤ 1/6 := by rw [div_le (by grind)]; grind
  have hf := surplus_mono (c := ratio (d:R)) h0 h1 (le_trans h2 h3) ht hl hu
  refine le_trans s.traceBound ?_
  apply mul_le_mul_of_nonneg_right _ (by grind)
  apply mul_le_mul_of_nonneg_right _ (by grind)
  simpa [fQ,surplusAt,ratio] using hf

theorem Local.majorant (h : Local s b) :
    0 ≤ fQ d b ∧ Bound s.m (ev (mQ d b)) := by
  have hD := six (R := R) h.dim
  have hp := pos_div (show 0 < (d:R)-1 by grind) (show 0 < (d:R)+1 by grind)
  change 0 < ratio (d:R) at hp
  obtain ⟨h0,h1,h2,h3⟩ := h.beta
  have hc : 0 < 2*ratio (d:R)*(1-ev b.b1) := mul_pos (by grind) (by grind)
  have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ratio (d:R)*s.m^2 from
    mul_nonneg (by grind) sq_nonneg)
  have hf := h.surplus
  have ha : s.m^2 ≤ ev (fQ d b)*(d:R)*d / (2*ratio (d:R)*(1-ev b.b1)) := by
    rw [le_div hc]; grind
  have hn := le_trans sq_nonneg ha
  rw [le_div hc] at hn
  have hdpos : (0:R) < d := by grind
  have hfn : (0:R) ≤ ev (fQ d b) := by
    rw [← mul_le_mul_iff_of_pos_right hdpos, ← mul_le_mul_iff_of_pos_right hdpos]
    grind
  have hraw : Bound (s.m^2) (ev (fQ d b * (d:Rat) * (d:Rat) /
      (2*ratio (d:Rat)*(1-b.b1)))) := ⟨sq_nonneg,by simpa [ratio] using ha⟩
  have hr := hi_bound hraw
  have he : root (s.m^2) = s.m := by
    have := s.realTrace.1
    have := s.magnitude
    have hh := nn (s.m^2)
    have hsq := sq (s.m^2) sq_nonneg
    exact le_antisymm (of_sq (by grind) (by grind)) (of_sq hh (by grind))
  rw [he] at hr
  exact ⟨of_ev_nn hfn,hr⟩

theorem Local.lowRoot (h : Local s b) : Bound (ev (tQ b)) (root (1-s.δ)) := by
  have hq := h.outer.delta.2.1
  apply lo_bound (by grind)
  have := h.delta.2.2.1
  simp; grind

theorem Local.traces (h : Local s b) : Bound (ev (xQ v b)) s.x ∧ Bound s.x (ev (yQ d v b)) := by
  have ht := h.lowRoot.le
  have hm := h.majorant.2.le
  have hx0 := ev_nonneg (R := R) h.outer.x.1
  have hl : ev b.x0 ≤ s.x := h.inside.2.2.2.2.1
  have hu : s.x ≤ ev b.x1 := h.inside.2.2.2.2.2
  have hs := s.signs
  have := s.magnitude
  simp [xQ,yQ]
  unfold smaller larger
  constructor <;> constructor <;> grind

theorem Local.feasible (h : Local s b) :
    ¬(xQ v b > yQ d v b ∨ (d%2 = 1 ∧ mQ d b*mQ d b < 1-b.q)) := by
  rintro (ha|⟨ho,ha⟩)
  · have := ev_lt (R := R) ha
    have := h.traces.1.le; have := h.traces.2.le
    grind
  · have := ev_lt (R := R) ha
    simp at this
    have := s.odd ho h.parity
    have := (h.majorant.2.mul h.majorant.2).le
    have := h.delta.2.2.1
    grind

theorem Local.remainder (h : Local s b) :
    Bound (s.m*s.m-s.x*s.x) (ev (eQ d v b)) := by
  have hm := (h.majorant.2.mul h.majorant.2).le
  have hx := (h.traces.1.mul h.traces.1).le
  have hx' := le_sq s.realTrace.1 s.magnitude
  simp [eQ]
  constructor <;> grind

end
end PPT.Finite

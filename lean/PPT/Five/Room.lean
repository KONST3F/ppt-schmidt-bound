
import PPT.Five.HeadTransfer
import PPT.Finite.Pressure

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (Box Axis Point Inside Descends splitBox ev ev_add ev_sub ev_mul ev_div ev_pow
  ev_nat ev_lit ev_min ev_max ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev8 ev10 ev11 ev14 ev16 ev32 ev73 ev87
  ev100 ev204 ev368 ev739 ev1000 ev_le ev_lt ev_nonneg ev_pos of_ev_nn
  larger smaller asCut Roots Bound)
open PPT.Finite.Roots
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Roots R]
variable {s : Controls R 1} {b : Box}

private theorem ev9m : (ev 9 : R)=9 := ev_lit 9
private theorem ev15m : (ev 15 : R)=15 := ev_lit 15
private theorem ev25m : (ev 25 : R)=25 := ev_lit 25
private theorem ev26m : (ev 26 : R)=26 := ev_lit 26
private theorem ev36m : (ev 36 : R)=36 := ev_lit 36
private theorem ev52m : (ev 52 : R)=52 := ev_lit 52
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev8 ev9m ev10 ev11 ev14 ev15m ev16 ev25m ev26m ev32 ev36m ev52m
  ev73 ev87 ev100 ev204 ev368 ev739 ev1000

def m2 (s : Controls R v) : R := s.t/(1-s.β)
def traceResid (s : Controls R v) : R := m2 s-s.x*s.x
def oddResid (s : Controls R v) : R := s.x*s.x-(1-s.δ)
def eQ (b : Box) : Rat := max 0 (m2Q b-xloQ 1 b*xloQ 1 b)
def x2Q (b : Box) : Rat := max 0 (xhiQ 1 b*xhiQ 1 b-(1-b.q))
def uQ5 (b : Box) : Rat := 1-b.b1/2
def momentQ5 (b : Box) : Rat := (1+(1-b.q))/(2*(1-b.q)*tQ b)

theorem Local.parameter5 (h : Local s b) : Bound s.δ (ev b.q) :=
  ⟨s.delta.1,h.inside.2.2.2.1⟩
theorem Local.beta5 (h : Local s b) : Bound s.β (ev b.b1) :=
  ⟨s.beta.1,h.inside.2.1⟩
theorem Local.beta_lower5 (h : Local s b) : Bound (ev b.b0) s.β :=
  ⟨ev_nonneg h.outer.beta.1, h.inside.1⟩
theorem Local.trace_square (_h : Local s b) : s.x*s.x ≤ m2 s := by
  unfold m2
  apply (PPT.Finite.le_div (show 0 < 1-s.β by have := s.beta.2; grind)).mpr
  have := s.traceLower
  grind

/-- All residuals are nonnegative BEFORE outward interval substitution. -/
theorem Local.traceResidual (h : Local s b) : Bound (traceResid s) (ev (eQ b)) := by
  have hlo : (ev (xloQ 1 b))*(ev (xloQ 1 b):R) ≤ s.x*s.x := by
    have H := h.xclip.1.mul h.xclip.1
    exact H.le
  have hhi := h.majorant.2.le
  have hs := h.trace_square
  have he : traceResid s ≤ ev (m2Q b - xloQ 1 b*xloQ 1 b) := by
    change s.t/(1-s.β)-s.x*s.x ≤ _
    simp; grind
  constructor
  · unfold traceResid
    grind
  · unfold eQ
    rw [ev_max,ev0]
    apply le_trans he
    unfold larger
    split <;> grind

theorem Local.oddResidual (h : Local s b) : Bound (oddResid s) (ev (x2Q b)) := by
  have hx := s.signs.1
  rw [Semiring.natCast_one] at hx
  have hn := PPT.Finite.le_sq (nn (1-s.δ)) (show (root (1-s.δ):R)≤s.x by grind)
  rw [sq _ (by have := s.delta.2; grind)] at hn
  have hx2 := (h.xclip.2.mul h.xclip.2).le
  have hd := h.parameter5.le
  unfold oddResid x2Q
  rw [ev_max,ev0]
  simp
  unfold larger
  constructor <;> grind

theorem Local.rootQ_pos (h : Local s b) : 0 < tQ b := by
  exact lo_pos_of_fifteenth (show 1/15≤1-b.q by have := h.outer.delta.2.1; grind)

theorem Local.moment5 (h : Local s b) :
    Bound (PPT.Finite.moment (1-s.δ) (root (1-s.δ))) (ev (momentQ5 b)) := by
  have ha := ev_pos (R:=R) (show (0:Rat)<1-b.q by have := h.outer.delta.2.1; grind)
  have ht := ev_pos (R:=R) h.rootQ_pos
  have hα : (ev (1-b.q):R) ≤ 1-s.δ := by simp; have := h.parameter5.le; grind
  have he := PPT.Finite.lowerMoment ha hα ht h.alpha_root.le
  simpa only [PPT.Finite.moment,momentQ5,ev_add,ev_mul,ev_div,ev1,ev2] using he

def pressure5 (b : R) := (4*(1-b/2)*(1-b/2)*26*26/36-52)/25
def gain5 (b t : R) := (2*b-b*b)*(1-(1-t)/(5*(1+t)))^2
def tail5 (b M : R) := 739/100*b*b*M

def roomQ5 (b : Box) : Rat :=
  pressure5 (b.b1:Rat)+gain5 b.b0 (tQ b)-headBound 1 (uQ5 b) b.q-tail5 b.b1 (momentQ5 b)

def weight5 (β : R) : R := smaller 4 (8*(1-β/2)*(1-β/2)*26/36-2)

def room5 (s : Controls R 1) (z : R) : R :=
  pressure5 s.β + gain5 s.β (root (1-s.δ)) - z -
  tail5 s.β (PPT.Finite.moment (1-s.δ) (root (1-s.δ)))

theorem Local.weight5_lower (h : Local s b) :
    (ev (headAq5 (uQ5 b)):R) ≤ weight5 s.β := by
  have hβ := h.beta5.le
  have hB := ev_le (R:=R) h.outer.beta.2.1
  simp at hB
  have hu : Bound (1-ev b.b1/2) (1-s.β/2) := ⟨by grind,by grind⟩
  have hh := ((((PPT.Finite.same (show (0:R)≤8 by grind)).mul hu).mul hu).mul
    (PPT.Finite.same (show (0:R)≤26 by grind))).scale (show (0:R)<36 by grind)
  have hlow := hh.le
  unfold weight5 headAq5 uQ5
  simp
  unfold smaller
  split <;> split <;> grind

theorem Local.room5_lower (h : Local s b) {z : R} (hz : HeadWitness (weight5 s.β) s.δ z) :
    (ev (roomQ5 b):R) ≤ room5 s z := by
  have hA : weight5 s.β ≤ 4 := by unfold weight5 smaller; split <;> grind
  have hhead := head_transfer5 hA h.weight5_lower s.delta.1 h.parameter5.le h.outer.delta.2.1 hz
  have hB := ev_le (R:=R) h.outer.beta.2.1
  simp at hB
  have hβ := h.beta5.le
  have hu : Bound (1-ev b.b1/2) (1-s.β/2) := ⟨by grind,by grind⟩
  have hp := (((((PPT.Finite.same (show (0:R)≤4 by grind)).mul hu).mul hu).mul
    (PPT.Finite.same (show (0:R)≤26 by grind))).mul
    (PPT.Finite.same (show (0:R)≤26 by grind))).scale (show (0:R)<36 by grind)
  have hp0 := hp.le
  have hp1 : (ev (pressure5 (b.b1:Rat)):R) ≤ pressure5 s.β := by
    simp [pressure5]
    apply PPT.Finite.mono_div _ (by grind)
    grind
  have hbt := h.beta_lower5
  have hs := PPT.Finite.skew_bounds h.alpha_root.nn h.alpha_root.le
    (PPT.Finite.of_sq (show (0:R)≤1 by grind) (by rw [sq _ (by have := s.delta.2; grind)]; have := s.delta.1; grind))
  have hs0 : root (1-s.δ) ≤ (1:R) := PPT.Finite.of_sq (show (0:R)≤1 by grind)
    (by rw [sq _ (by have := s.delta.2; grind)]; have := s.delta.1; grind)
  have hα := hs.1
  have hs1 := (hα.scale (show (0:R)<5 by grind)).le
  have hs2 : PPT.Finite.skew (ev (tQ b))/5 ≤ (1:R) := (PPT.Finite.div_le (show (0:R)<5 by grind)).2 (by
    have hs3 : PPT.Finite.skew (ev (tQ b):R) ≤ 1 := hs.2
    grind)
  have hg1 := ((PPT.Finite.betaGain hbt.nn hbt.le (by have := s.beta.2; grind)).mul
    (show Bound (1-PPT.Finite.skew (ev (tQ b))/5) (1-PPT.Finite.skew (root (1-s.δ))/5) from
      ⟨by grind,by grind⟩).sq).le
  have skew_id (t : R) : PPT.Finite.skew t/5 = (1-t)/(5*(1+t)) := by
    unfold PPT.Finite.skew
    simp only [Field.div_eq_mul_inv]
    rw [Field.inv_mul]
    grind
  have hg : (ev (gain5 (b.b0:Rat) (tQ b)):R) ≤ gain5 s.β (root (1-s.δ)) := by
    simpa [gain5,skew_id] using hg1
  have ht : tail5 s.β (PPT.Finite.moment (1-s.δ) (root (1-s.δ))) ≤
      (ev (tail5 b.b1 (momentQ5 b)):R) := by
    simpa [tail5] using ((((PPT.Finite.same (show (0:R) ≤ 739/100 by grind)).mul
      h.beta5).mul h.beta5).mul h.moment5).le
  unfold roomQ5 room5
  simp only [ev_add,ev_sub]
  grind

#print axioms Local.traceResidual
#print axioms Local.oddResidual
#print axioms Local.moment5
#print axioms Local.room5_lower
end
end PPT.Five


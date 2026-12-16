import PPT.Five.Arithmetic
import PPT.Five.Domain
import PPT.Finite.Domain

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (Box Axis Point Inside Descends splitBox ev ev_add ev_sub ev_mul ev_div ev_pow
  ev_nat ev_lit ev_min ev_max ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev10 ev11 ev14 ev16 ev32 ev73 ev87
  ev100 ev204 ev368 ev739 ev1000 ev_le ev_lt ev_nonneg of_ev_nn
  larger smaller asCut Roots Bound)
open PPT.Finite.Roots
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev10 ev11 ev14 ev16 ev32 ev73 ev87 ev100 ev204 ev368 ev739 ev1000
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Roots R]

private theorem ev6' : (ev 6 : R) = 6 := PPT.Finite.ev_lit 6
private theorem ev15' : (ev 15 : R) = 15 := PPT.Finite.ev_lit 15
private theorem ev25' : (ev 25 : R) = 25 := PPT.Finite.ev_lit 25
attribute [local simp] ev6' ev15' ev25'

theorem hi_bound5 {a : R} {q : Rat} (h : Bound a (ev q)) : Bound (root a) (ev (hi q)) := by
  have hq := of_ev_nn h.hi
  have hu := ev_lt (R := R) (root_enclosure q hq).2.2
  rw [ev_mul] at hu
  have hh : 0 ≤ hi q := by
    unfold hi; rw [← Rat.divInt_ofNat,
      Rat.divInt_nonneg_iff_of_pos_right (Int.natCast_pos.mpr (show 0 < scale by decide))]
    exact Int.natCast_nonneg _
  refine ⟨nn a, PPT.Finite.of_sq (ev_nonneg hh) ?_⟩
  rw [sq _ h.nn]
  have := h.le
  grind

theorem lo_bound5 {a : R} {q : Rat} (hq : 0 ≤ q) (h : ev q ≤ a) : Bound (ev (lo q)) (root a) := by
  obtain ⟨h0,h1,_⟩ := root_enclosure q hq
  have hu := ev_le (R := R) h1
  rw [ev_mul] at hu
  refine ⟨ev_nonneg h0, PPT.Finite.of_sq (nn a) ?_⟩
  rw [sq _ (le_trans (ev_nonneg hq) h)]
  grind

omit [Roots R] in
theorem surplus_eval (b δ : Rat) : (ev (f b δ) : R) = surplus5 (ev b) (ev δ) := by
  unfold f surplus5
  simp
  grind

def fQ (box : Box) : Rat := f box.b0 box.d0
def qroot (box : Box) : Rat := (2/3)^2+25*fQ box/15
def m2Q (box : Box) : Rat := 25*fQ box/((1-box.b1)*(2/3+lo (qroot box)))
def tQ (box : Box) : Rat := lo (1-box.q)
def xloQ (v : Nat) (box : Box) : Rat := max box.x0 ((v : Rat)-1+tQ box)
def xhiQ (v : Nat) (box : Box) : Rat :=
  min (min box.x1 ((v : Rat)+1-tQ box)) (hi (m2Q box))

structure Outer (b : Box) : Prop where
  beta : 0 ≤ b.b0 ∧ b.b1 ≤ 1/4 ∧ b.b0 ≤ b.b1
  delta : 0 ≤ b.d0 ∧ b.q ≤ 14/15 ∧ b.d0 ≤ b.q
  x : 0 ≤ b.x0 ∧ b.x1 ≤ 5 ∧ b.x0 ≤ b.x1

theorem outer {b : Box} (hb : Descends rootBox b) : Outer b := by
  induction hb with
  | refl => constructor <;> decide +kernel
  | low a _ ih =>
    obtain ⟨_,_,_⟩ := ih
    cases a <;> constructor <;> simp only [splitBox] <;> grind
  | high a _ ih =>
    obtain ⟨_,_,_⟩ := ih
    cases a <;> constructor <;> simp only [splitBox] <;> grind

/-- Dimension-five hypotheses before any analytic leaf test. The trace
bound is the strengthened quadratic trace inequality, not its weak version. -/
structure Controls (R : Type u) [Field R] [LE R] [Roots R] (v : Nat) where
  β : R
  δ : R
  x : R
  t : R
  signN : 1 ≤ v
  beta : 0 ≤ β ∧ β ≤ 1/4
  delta : 0 ≤ δ ∧ δ ≤ 14/15
  realTrace : 0 ≤ x ∧ x ≤ 5
  signs : (v:R)-1+root (1-δ) ≤ x ∧ x ≤ (v:R)+1-root (1-δ)
  traceLower : (1-β)*x^2 ≤ t
  traceUpper : (4/3)*t+t^2/15 ≤ 25*surplus5 β δ

variable {v : Nat} {s : Controls R v} {b : Box}

def Controls.pt (s : Controls R v) : Point := ⟨asCut s.β,asCut s.δ,asCut s.x⟩

theorem Controls.initial (s : Controls R v) : Inside s.pt rootBox := by
  unfold Controls.pt asCut Inside rootBox
  simp only [ev0,ev1,ev4,ev14,ev15',ev5,ev_div]
  exact ⟨s.beta.1,s.beta.2,s.delta.1,s.delta.2,s.realTrace.1,s.realTrace.2⟩

structure Local (s : Controls R v) (b : Box) : Prop where
  outer : Outer b
  inside : Inside s.pt b

theorem Local.f_upper (h : Local s b) : Bound (surplus5 s.β s.δ) (ev (fQ b)) := by
  have hβ : ev b.b0 ≤ s.β := h.inside.1
  have hδ : ev b.d0 ≤ s.δ := h.inside.2.2.1
  have hU := surplus5_mono (ev_nonneg h.outer.beta.1) hβ s.beta.2
    (ev_nonneg h.outer.delta.1) hδ (by have := s.delta.2; grind)
  have ht0 : 0 ≤ s.t :=
    le_trans (mul_nonneg (by have := s.beta.2; grind) sq_nonneg) s.traceLower
  have hUpper := s.traceUpper
  have := sq_nonneg (a := s.t)
  refine ⟨by grind, ?_⟩
  simpa only [fQ,surplus_eval] using hU

theorem Local.alpha_root (h : Local s b) : Bound (ev (tQ b)) (root (1-s.δ)) := by
  unfold tQ
  apply lo_bound5 (by have := h.outer.delta.2.1; grind)
  have hq : s.δ ≤ ev b.q := h.inside.2.2.2.1
  simp; grind

theorem Local.majorant (h : Local s b) :
    0 ≤ fQ b ∧ Bound (s.t/(1-s.β)) (ev (m2Q b)) := by
  have hf := h.f_upper
  have hfn := of_ev_nn hf.hi
  have hq : 0 ≤ qroot b := by
    unfold qroot
    have := sq_nonneg (a := ((2/3):Rat))
    grind
  have qroot_ev : (ev (qroot b) : R) = (2/3)^2+25*ev (fQ b)/15 := by
    unfold qroot
    simp
  have hlo := lo_bound5 (R := R) hq (show ev (qroot b) ≤ ev (qroot b) by grind)
  rw [qroot_ev] at hlo
  have ht0 : 0 ≤ s.t :=
    le_trans (mul_nonneg (by have := s.beta.2; grind) sq_nonneg) s.traceLower
  have hTrace := trace_bound5 ht0 hf.hi
    (le_trans s.traceUpper (mul_le_mul_of_nonneg_left hf.le (by grind)))
  have htlo : Bound s.t (25*ev (fQ b)/(2/3+ev (lo (qroot b)))) := by
    have hn0 : 0 ≤ (25:R)*ev (fQ b) := mul_nonneg (by grind) hf.hi
    have hpos : (0:R) < 2/3+ev (lo (qroot b)) := by have := hlo.nn; grind
    have hden : (2/3:R) + ev (lo (qroot b)) ≤ 2/3+root ((2/3:R)^2+25*ev (fQ b)/15) := by
      have := hlo.le; grind
    exact ⟨ht0,le_trans hTrace ((PPT.Finite.same hn0).div hpos hden).le⟩
  have b1u : (ev b.b1 : R) ≤ 1/4 := by
    have := ev_le (R:=R) h.outer.beta.2.1
    simpa [ev_lit] using this
  have b1v : s.β ≤ ev b.b1 := h.inside.2.1
  have hb : (0:R) < 1-ev b.b1 := by grind
  have hquot := htlo.div hb (show (1-ev b.b1 : R) ≤ 1-s.β by grind)
  have hqexpr : (ev (m2Q b) : R) =
      (25*ev (fQ b)/(2/3+ev (lo (qroot b))))/(1-ev b.b1) := by
    unfold m2Q
    simp
    simp only [Field.div_eq_mul_inv]
    rw [Field.inv_mul]
    grind
  rw [hqexpr]
  exact ⟨hfn,hquot⟩

theorem Local.xclip (h : Local s b) :
    Bound (ev (xloQ v b)) s.x ∧ Bound s.x (ev (xhiQ v b)) := by
  have hlo := h.alpha_root.le
  have hx0 := ev_nonneg (R:=R) h.outer.x.1
  have hxl : ev b.x0 ≤ s.x := h.inside.2.2.2.2.1
  have hxh : s.x ≤ ev b.x1 := h.inside.2.2.2.2.2
  have hx := s.realTrace.1
  have hp := s.beta.2
  have hmono : s.x^2 ≤ s.t/(1-s.β) :=
    (PPT.Finite.le_div (by grind)).mpr (by have := s.traceLower; grind)
  have hm2 := le_trans hmono h.majorant.2.le
  have hp2 := h.majorant.2.hi
  have hmRoot := hi_bound5 (show Bound (s.x^2) (ev (m2Q b)) from ⟨sq_nonneg,hm2⟩)
  have hsq := sq (s.x^2) sq_nonneg
  have hs : s.x ≤ root (s.x^2) := PPT.Finite.of_sq (nn _) (by grind)
  have hmh := le_trans hs hmRoot.le
  have hsign := s.signs
  have hlo2 : (v:R)-1+ev (tQ b) ≤ s.x := by grind
  have hhi2 : s.x ≤ (v:R)+1-ev (tQ b) := by grind
  unfold xloQ xhiQ
  simp only [ev_add,ev_sub,ev_min,ev_max,ev_nat,ev1]
  unfold smaller larger
  constructor <;> constructor <;> grind

theorem Local.not_empty (h : Local s b) : accepts v b .empty = false := by
  have hfp := h.majorant.1
  have htrace := h.xclip
  have hxq : ¬xhiQ v b < xloQ v b := by
    intro ht
    have := ev_lt (R:=R) ht
    have := htrace.1.le
    have := htrace.2.le
    grind
  have hodd : ¬m2Q b < 1-b.q := by
    have hv := natCast_le_natCast_of_le (R:=R) 1 v s.signN
    have := s.signs.1
    have h2 := PPT.Finite.le_sq (nn (1-s.δ)) (show root (1-s.δ) ≤ s.x by grind)
    rw [sq _ (by have := s.delta.2; grind)] at h2
    have hβ := s.beta.2
    have h2' : s.x^2 ≤ s.t/(1-s.β) :=
      (PPT.Finite.le_div (by grind)).mpr (by have := s.traceLower; grind)
    have h3 := h.majorant.2.le
    have hδ : s.δ ≤ ev b.q := h.inside.2.2.2.1
    intro hp
    have hp' := ev_lt (R:=R) hp
    simp at hp'
    grind
  cases b with
  | mk b0 b1 d0 q x0 x1 =>
    unfold fQ at hfp
    simp only at hfp
    unfold accepts
    simp only [show ¬ f b0 d0 < 0 by grind, ite_false]
    unfold m2Q qroot fQ at hodd
    unfold xhiQ xloQ m2Q qroot fQ tQ at hxq
    simp_all only [not_lt, _root_.not_or, not_false_eq_true, ite_false]
    grind

#print axioms Local.majorant
#print axioms Local.xclip
#print axioms Local.not_empty
end
end PPT.Five


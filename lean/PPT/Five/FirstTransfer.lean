
import PPT.Five.Room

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

private theorem ev9f : (ev 9 : R)=9 := ev_lit 9
private theorem ev25f : (ev 25 : R)=25 := ev_lit 25
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev8 ev9f ev10 ev11 ev14 ev16 ev25f ev32
  ev73 ev87 ev100 ev204 ev368 ev739 ev1000

def majorK5 (δ : R) := 10*δ-δ*δ
def trimT5 (s : Controls R 1) : R := by
  classical
  exact if s.β=0 then 5 else smaller 5 (root ((1-s.β)*traceResid s/s.β))

def majorWQ5 (b : Box) : Rat :=
  min (b.b1*majorK5 b.q)
      ((xhiQ 1 b*hi ((1-b.b0)*eQ b)+hi (x2Q b*(9*b.b1+(1-b.b0)*eQ b)))^2)

def trimTQ5 (b : Box) : Rat :=
  if b.b0=0 then 5 else min 5 (hi ((1-b.b0)*eQ b/b.b0))

def majorCQ5 (b : Box) : Rat :=
  min (hi (majorK5 b.q)) (xhiQ 1 b*trimTQ5 b+hi (x2Q b*(9+trimTQ5 b*trimTQ5 b)))

def diskRho5 (q a : R) := (1-a*a-q)/10

def diskU5 (ρ C : R) := (root (ρ+(C/10)*(C/10))+C/10)^2
def diskUQ5 (ρ C : Rat) := (hi (ρ+(C/10)*(C/10))+C/10)^2
def diskCost5 (β δ ρ B U W : R) :=
  2*(B*(δ+5*ρ)+5*U*ρ/4)^2*(β*ρ+W/100)

structure FirstWitness5 (s : Controls R 1) (z W C : R) : Prop where
  weightedNN : 0 ≤ W
  centerNN : 0 ≤ C
  boundW : W ≤ s.β*majorK5 s.δ ∧
    W ≤ (s.x*root ((1-s.β)*traceResid s)+
      root (oddResid s*(9*s.β+(1-s.β)*traceResid s)))^2
  boundC : C ≤ root (majorK5 s.δ) ∧
    C ≤ s.x*trimT5 s+root (oddResid s*(9+trimT5 s*trimT5 s))
  pressure : ∀ i B, primitiveTable i = some B → ∀ ρ U : R,
    0 < ρ → 10*ρ+s.δ ≤ 1-(ev (frac i):R)*ev (frac i) →
    diskU5 ρ C ≤ U → U ≤ 1/2 →
    room5 s z*(5*ρ)^2 ≤ diskCost5 s.β s.δ ρ (ev B) U W

theorem Local.majorK5 (h : Local s b) : Bound (PPT.Five.majorK5 s.δ) (ev (PPT.Five.majorK5 b.q)) := by
  have hd := h.parameter5
  have hq := ev_le (R:=R) (show b.q≤1 by have := h.outer.delta.2.1; grind)
  have hu : (ev b.q:R) ≤ 1 := by simpa only [ev1] using hq
  have hG := mul_nonneg hd.nn (show (0:R)≤10-s.δ by have := s.delta.2; grind)
  have hP := mul_nonneg (show (0:R)≤ev b.q-s.δ by have := h.parameter5.le; grind)
    (show (0:R)≤10-ev b.q-s.δ by have := s.delta.2; grind)
  unfold PPT.Five.majorK5
  simp only [ev_sub,ev_mul,ev10]
  constructor <;> grind

theorem Local.cast_b_residue (h : Local s b) :
    Bound ((1-s.β)*traceResid s) (ev ((1-b.b0)*eQ b)) := by
  have hB := h.beta_lower5.le
  have hL : Bound (1-s.β) (1-ev b.b0) := ⟨by have := s.beta.2; grind,by grind⟩
  simpa only [ev_sub,ev_mul,ev1] using hL.mul h.traceResidual

theorem Local.weighted5 (h : Local s b) {z W C : R} (hf : FirstWitness5 s z W C) :
    Bound W (ev (majorWQ5 b)) := by
  have h1 := h.beta5.mul h.majorK5
  have h2 := h.cast_b_residue
  have h3 := h.oddResidual.mul (((PPT.Finite.same (show (0:R)≤9 by grind)).mul h.beta5).add h2)
  have h3' : Bound (oddResid s*(9*s.β+(1-s.β)*traceResid s))
      (ev (x2Q b*(9*b.b1+(1-b.b0)*eQ b))) := by simpa using h3
  have h4 := ((h.xclip.2.mul (hi_bound5 h2)).add (hi_bound5 h3')).sq
  have hW1 : Bound W (ev (b.b1*PPT.Five.majorK5 b.q)) := ⟨hf.weightedNN,by simp; exact le_trans hf.boundW.1 h1.le⟩
  have hW2 : Bound W (ev ((xhiQ 1 b*hi ((1-b.b0)*eQ b)+hi (x2Q b*(9*b.b1+(1-b.b0)*eQ b)))^2)) :=
    ⟨hf.weightedNN, by simp; exact le_trans hf.boundW.2 h4.le⟩
  unfold majorWQ5
  rw [ev_min]
  have he : smaller W W=W := by unfold smaller; simp
  simpa only [he] using hW1.min hW2

theorem Local.trim_bound5 (h : Local s b) : Bound (trimT5 s) (ev (trimTQ5 b)) := by
  unfold trimTQ5 trimT5
  by_cases hb0 : b.b0=0
  · rw [ite_eq_left hb0,ev5]
    split
    · exact PPT.Finite.same (by grind)
    · unfold smaller; split <;> have := nn ((1-s.β)*traceResid s/s.β) <;> constructor <;> grind
  · have hb := h.beta_lower5
    have hb' : (0:Rat)<b.b0 := by have := h.outer.beta.1; grind
    have hbR := ev_pos (R:=R) hb'
    have hβ : (0:R)<s.β := lt_of_lt_of_le hbR hb.le
    rw [ite_eq_right hb0,ite_eq_right (show s.β≠0 by grind),ev_min,ev5]
    have hn0 := h.cast_b_residue
    have hrat := hi_bound5 (show Bound ((1-s.β)*traceResid s/s.β) (ev ((1-b.b0)*eQ b/b.b0)) from
      by simpa only [ev_div] using hn0.div hbR hb.le)
    exact (PPT.Finite.same (show (0:R)≤5 by grind)).min hrat

theorem Local.center5 (h : Local s b) {z W C : R} (hf : FirstWitness5 s z W C) :
    Bound C (ev (majorCQ5 b)) := by
  have ht := h.trim_bound5
  have hA := hi_bound5 h.majorK5
  have hB := h.oddResidual.mul ((PPT.Finite.same (show (0:R)≤9 by grind)).add (ht.mul ht))
  have hB' : Bound (oddResid s*(9+trimT5 s*trimT5 s))
      (ev (x2Q b*(9+trimTQ5 b*trimTQ5 b))) := by simpa using hB
  have hC := (h.xclip.2.mul ht).add (hi_bound5 hB')
  have hA' : Bound C (ev (hi (PPT.Five.majorK5 b.q))) := ⟨hf.centerNN,le_trans hf.boundC.1 hA.le⟩
  have hC' : Bound C (ev (xhiQ 1 b*trimTQ5 b+hi (x2Q b*(9+trimTQ5 b*trimTQ5 b)))) :=
    ⟨hf.centerNN,by simp; exact le_trans hf.boundC.2 hC.le⟩
  unfold majorCQ5
  rw [ev_min]
  have he : smaller C C=C := by unfold smaller; simp
  simpa only [he] using hA'.min hC'

theorem diskU_bound5 {ρ C : R} {p D : Rat} (hρ : Bound ρ (ev p)) (hc : Bound C (ev D)) :
    Bound (diskU5 ρ C) (ev (diskUQ5 p D)) := by
  have ho := hc.scale (show 0<(10:R) by grind)
  have hh : Bound (ρ+C/10*(C/10)) (ev (p+(D/10)*(D/10))) := by
    simpa only [ev_add,ev_mul,ev_div,ev10] using hρ.add (ho.mul ho)
  have hu := ((hi_bound5 hh).add ho).sq
  simpa only [diskU5,diskUQ5,ev_add,ev_div,ev_pow,ev10] using hu

structure FirstTest5 (b : Box) (i : Nat) (B : Rat) : Prop where
  lookup : primitiveTable i = some B
  gap : b.q < 1-frac i*frac i
  uBound : diskUQ5 (diskRho5 b.q (frac i)) (majorCQ5 b) ≤ 1/2
  strict : let ρ := diskRho5 b.q (frac i)
    diskCost5 b.b1 b.q ρ B (diskUQ5 ρ (majorCQ5 b)) (majorWQ5 b) <
      roomQ5 b*(5*ρ)^2

theorem Local.first_test5 (h : Local s b) {i : Nat} (ha : accepts 1 b (.first i) = true) :
    ∃ B, FirstTest5 b i B := by
  have he := h.not_empty
  cases b with
  | mk b0 b1 d0 q x0 x1 =>
    have hfp : ¬ f b0 d0 < 0 := by
      have hf:=h.majorant.1
      unfold fQ at hf
      exact Rat.not_lt.mpr hf
    let m₂ := m2Q ⟨b0,b1,d0,q,x0,x1⟩
    have hNO : ¬ (xhiQ 1 ⟨b0,b1,d0,q,x0,x1⟩ < xloQ 1 ⟨b0,b1,d0,q,x0,x1⟩ ∨
        m₂ < 1-q) := by
      unfold accepts at he
      simp only [ite_eq_right hfp] at he
      simp only [m₂,xhiQ,xloQ,m2Q,qroot,fQ,tQ]
      intro hh
      simp only [ite_eq_left hh] at he
      contradiction
    simp only [m₂] at hNO
    unfold xhiQ xloQ m2Q qroot fQ tQ at hNO
    unfold accepts at ha
    simp only [ite_eq_right hfp,ite_eq_right hNO] at ha
    cases hh : primitiveTable i with
    | none => simp [hh] at ha
    | some B =>
      simp only [hh] at ha
      have hc := _root_.of_decide_eq_true ha
      have h26 : 25+((1:Nat):Rat)^2=26 := by decide +kernel
      have h36 : (26:Rat)+10=36 := by decide +kernel
      have h52 : (2:Rat)*26=52 := by decide +kernel
      refine ⟨B,hh,?_,?_,?_⟩
      · exact hc.1
      · simpa only [diskRho5,diskUQ5,majorCQ5,PPT.Five.majorK5,trimTQ5,x2Q,eQ,
          m2Q,qroot,fQ,tQ,xloQ,xhiQ] using hc.2.1
      · simpa only [diskRho5,diskCost5,diskUQ5,majorCQ5,PPT.Five.majorK5,trimTQ5,majorWQ5,
          x2Q,eQ,m2Q,qroot,fQ,tQ,xloQ,xhiQ,roomQ5,pressure5,gain5,tail5,uQ5,momentQ5,
          h26,h36,h52] using hc.2.2

theorem Local.first_reject5 (h : Local s b) {z W C : R} {i : Nat}
    (hh : HeadWitness (weight5 s.β) s.δ z) (hf : FirstWitness5 s z W C)
    (ha : accepts 1 b (.first i) = true) : False := by
  obtain ⟨B,hb⟩ := h.first_test5 ha
  let p := diskRho5 b.q (frac i)
  let UQ := diskUQ5 p (majorCQ5 b)
  let ρ : R := ev p
  let U : R := ev UQ
  have hp0 : 0 < p := by
    unfold p diskRho5
    apply PPT.Finite.pos_div _ (show (0:Rat)<10 by decide +kernel)
    have := hb.gap
    grind
  have hp : 0 < ρ := ev_pos hp0
  have hA := ev_le (R:=R) hb.uBound
  have hU1 : U ≤ 1/2 := by simpa only [ev_div,ev1,ev2] using hA
  have hρL : 10*ρ+s.δ ≤ 1-(ev (frac i):R)*ev (frac i) := by
    have H : ρ*10 = 1-(ev (frac i):R)*ev (frac i)-ev b.q := by
      unfold ρ p diskRho5
      simp only [ev_div,ev_mul,ev_sub,ev1,ev10]
      exact Field.div_mul_cancel (show (10:R)≠0 by grind)
    have hδ := h.parameter5.le
    grind
  have hC := h.center5 hf
  have hW := h.weighted5 hf
  have hU : Bound (diskU5 ρ C) U := diskU_bound5 (PPT.Finite.same (le_of_lt hp)) hC
  have hP := hf.pressure i B hb.lookup ρ U hp hρL hU.le hU1
  have hB : 0 ≤ B := by
    have hx := hb.lookup
    unfold primitiveTable at hx
    split at hx
    all_goals first
      | simp only [Option.some.injEq] at hx
        subst B
        decide +kernel
      | cases hx
  have hρ := PPT.Finite.same (le_of_lt hp)
  have hδ := (h.parameter5.add ((PPT.Finite.same (show (0:R)≤5 by grind)).mul hρ))
  have hz1 := (PPT.Finite.same (ev_nonneg (R:=R) hB)).mul hδ
  have hz2 := (((PPT.Finite.same (show (0:R)≤5 by grind)).mul (PPT.Finite.same hU.hi)).mul hρ).scale
    (show (0:R)<4 by grind)
  have hz3 := ((h.beta5.mul hρ).add (hW.scale (show (0:R)<100 by grind)))
  have hD := ((PPT.Finite.same (show (0:R)≤2 by grind)).mul (hz1.add hz2).sq).mul hz3
  have hD' : diskCost5 s.β s.δ ρ (ev B) U W ≤
      ev (diskCost5 b.b1 b.q p B UQ (majorWQ5 b)) := by
    simpa [diskCost5,p,ρ,U,UQ] using hD.le
  have hG := ev_lt (R:=R) hb.strict
  have hG' : (ev (diskCost5 b.b1 b.q p B UQ (majorWQ5 b)):R) <
    (ev (roomQ5 b):R)*(5*ρ)^2 := by
    simpa only [ev_mul,ev_pow,ev5] using hG
  have hrr := h.room5_lower hh
  have hH := mul_le_mul_of_nonneg_right hrr (sq_nonneg (a:=5*ρ))
  grind

#print axioms Local.majorK5
#print axioms Local.cast_b_residue
#print axioms Local.trim_bound5
#print axioms Local.weighted5
#print axioms Local.center5
#print axioms diskU_bound5
#print axioms Local.first_test5
#print axioms Local.first_reject5
end
end PPT.Five


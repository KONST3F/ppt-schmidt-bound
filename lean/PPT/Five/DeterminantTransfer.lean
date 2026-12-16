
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

private theorem ev9d : (ev 9 : R)=9 := ev_lit 9
private theorem ev25d : (ev 25 : R)=25 := ev_lit 25
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev8 ev9d ev10 ev11 ev14 ev16 ev25d ev32
  ev73 ev87 ev100 ev204 ev368 ev739 ev1000

def rQ5 (b : Box) : Rat := min (min (hi (eQ b)/5) (hi (b.q/10))) (hi (x2Q b/5))
def detJ5 (δ r M m t : R) :=
  root (M*(1+11*r*r))+(1+14/5*r)*(11/10*δ*root M+2*m/(5*t))^2/3

def detJQ5 (b : Box) : Rat :=
  let r := rQ5 b
  let M := momentQ5 b
  hi (M*(1+11*r*r)) +
    (1+14/5*r)*(11/10*b.q*hi M + 2*hi (m2Q b)/(5*lo (tQ b)))^2/3

def detPrice5 (j : R) := (5/3)^3*j-(3/5)^2

structure DetWitness5 (s : Controls R 1) (z r : R) : Prop where
  lowerRadius : 0 ≤ r
  traceRadius : (5*r)^2 ≤ traceResid s
  spectralRadius : r^2 ≤ s.δ/10
  oddRadius : r^2 ≤ oddResid s/5
  pressure : room5 s z ≤ 2*s.β*detPrice5 (detJ5 s.δ r
    (PPT.Finite.moment (1-s.δ) (root (1-s.δ))) (root (m2 s)) (root (root (1-s.δ))))

theorem Local.radius5 (h : Local s b) {z r : R} (hr : DetWitness5 s z r) :
    Bound r (ev (rQ5 b)) := by
  have he := hi_bound5 h.traceResidual
  have hspec : Bound (s.δ/10) (ev (b.q/10)) := by
    simpa using h.parameter5.scale (show (0:R)<10 by grind)
  have hodd : Bound (oddResid s/5) (ev (x2Q b/5)) := by
    simpa using h.oddResidual.scale (show (0:R)<5 by grind)
  have hre : 5*r ≤ root (traceResid s) := by
    apply PPT.Finite.of_sq (nn _)
    rw [sq _ h.traceResidual.nn]
    exact hr.traceRadius
  have hS : r ≤ root (s.δ/10) := by
    apply PPT.Finite.of_sq (nn _)
    rw [sq _ hspec.nn]
    exact hr.spectralRadius
  have hO : r ≤ root (oddResid s/5) := by
    apply PPT.Finite.of_sq (nn _)
    rw [sq _ hodd.nn]
    exact hr.oddRadius
  have h1 : Bound r (ev (hi (eQ b)/5)) := ⟨hr.lowerRadius, by
    simp
    apply (PPT.Finite.le_div (show (0:R)<5 by grind)).mpr
    have H := le_trans hre he.le
    grind⟩
  have h2 : Bound r (ev (hi (b.q/10))) := ⟨hr.lowerRadius, le_trans hS (hi_bound5 hspec).le⟩
  have h3 : Bound r (ev (hi (x2Q b/5))) := ⟨hr.lowerRadius, le_trans hO (hi_bound5 hodd).le⟩
  unfold rQ5
  rw [ev_min,ev_min]
  have H := (h1.min h2).min h3
  have he : smaller r r=r := by unfold smaller; simp
  simpa only [he] using H

theorem Local.detJ_bound (h : Local s b) {z r : R} (hr : DetWitness5 s z r)
    (ht : 0 < lo (tQ b)) :
    Bound (detJ5 s.δ r (PPT.Finite.moment (1-s.δ) (root (1-s.δ)))
      (root (m2 s)) (root (root (1-s.δ)))) (ev (detJQ5 b)) := by
  have hb := h.radius5 hr
  have hM := h.moment5
  have hA' := hM.mul ((PPT.Finite.same (show (0:R)≤1 by grind)).add
    (((PPT.Finite.same (show (0:R)≤11 by grind)).mul hb).mul hb))
  have hA := hi_bound5 (show Bound ((PPT.Finite.moment (1-s.δ) (root (1-s.δ)))*(1+11*r*r))
      (ev (momentQ5 b*(1+11*rQ5 b*rQ5 b))) from by simpa using hA')
  have hR := ((PPT.Finite.same (show (0:R)≤1 by grind)).add
    ((PPT.Finite.same (show (0:R)≤14/5 by grind)).mul hb))
  have hd := ((PPT.Finite.same (show (0:R)≤11/10 by grind)).mul h.parameter5).mul (hi_bound5 hM)
  have hm := hi_bound5 (show Bound (m2 s) (ev (m2Q b)) from h.majorant.2)
  have hroot := lo_bound5 (le_of_lt h.rootQ_pos) h.alpha_root.le
  have hden := mul_pos (show (0:R)<5 by grind) (ev_pos (R:=R) ht)
  have he := ((PPT.Finite.same (show (0:R)≤2 by grind)).mul hm).div hden
    (mul_le_mul_of_nonneg_left hroot.le (show (0:R)≤5 by grind))
  have H := hA.add ((hR.mul (hd.add he).sq).scale (show (0:R)<3 by grind))
  simpa [detJ5,detJQ5] using H

theorem Local.det_test (h : Local s b) (ha : accepts 1 b .det = true) :
    0 < lo (tQ b) ∧ 2*b.b1*detPrice5 (detJQ5 b) < roomQ5 b := by
  have he := h.not_empty
  cases b with
  | mk b0 b1 d0 q x0 x1 =>
    have hfp : ¬ f b0 d0 < 0 := by
      have hf:=h.majorant.1
      unfold fQ at hf
      exact Rat.not_lt.mpr hf
    let m₂ := m2Q ⟨b0,b1,d0,q,x0,x1⟩
    let t := tQ ⟨b0,b1,d0,q,x0,x1⟩
    have hNO : ¬ (xhiQ 1 ⟨b0,b1,d0,q,x0,x1⟩ < xloQ 1 ⟨b0,b1,d0,q,x0,x1⟩ ∨
        m₂ < 1-q) := by
      unfold accepts at he
      simp only [ite_eq_right hfp] at he
      simp only [m₂,t,xhiQ,xloQ,m2Q,qroot,fQ,tQ]
      intro hh
      simp only [ite_eq_left hh] at he
      contradiction
    simp only [m₂] at hNO
    unfold xhiQ xloQ m2Q qroot fQ tQ at hNO
    unfold accepts at ha
    simp only [ite_eq_right hfp,ite_eq_right hNO,ite_true] at ha
    have hc := _root_.of_decide_eq_true ha
    have h26 : 25+((1:Nat):Rat)^2=26 := by decide +kernel
    have h36 : (26:Rat)+10=36 := by decide +kernel
    have h52 : (2:Rat)*26=52 := by decide +kernel
    simpa only [detPrice5,detJQ5,rQ5,momentQ5,uQ5,tQ,roomQ5,pressure5,gain5,tail5,eQ,x2Q,
      xhiQ,xloQ,m2Q,qroot,fQ,h26,h36,h52] using hc

theorem Local.reject_det5 (h : Local s b) {z r : R} (hh : HeadWitness (weight5 s.β) s.δ z)
    (hr : DetWitness5 s z r) (ha : accepts 1 b .det = true) : False := by
  obtain ⟨ht,hc⟩ := h.det_test ha
  have hj := h.detJ_bound hr ht
  have hp := mul_le_mul_of_nonneg_left hj.le (show (0:R)≤(5/3:R)^3 by grind)
  have hp' : detPrice5 (detJ5 s.δ r (PPT.Finite.moment (1-s.δ) (root (1-s.δ)))
      (root (m2 s)) (root (root (1-s.δ)))) ≤ ev (detPrice5 (detJQ5 b)) := by
    simp [detPrice5]
    grind
  have hRoom := h.room5_lower hh
  have hTest : 2*ev b.b1*(ev (detPrice5 (detJQ5 b)):R) < ev (roomQ5 b) := by
    simpa only [ev_mul,ev2] using ev_lt (R:=R) hc
  have hM : (1:R) ≤ PPT.Finite.moment (1-s.δ) (root (1-s.δ)) := by
    have hα : (0:R)<1-s.δ := by have := s.delta.2; grind
    have ht0 : root (1-s.δ) ≤ (1:R) := PPT.Finite.of_sq (show (0:R)≤1 by grind)
      (by rw [sq _ (le_of_lt hα)]; have := s.delta.1; grind)
    have ht1 : (0:R)<root (1-s.δ) := by
      have hh := nn (1-s.δ)
      have hs := sq (1-s.δ) (le_of_lt hα)
      grind
    unfold PPT.Finite.moment
    apply (PPT.Finite.le_div (mul_pos (mul_pos (by grind) hα) ht1)).mpr
    have H := mul_le_mul_of_nonneg_left ht0 (show (0:R)≤2*(1-s.δ) by grind)
    have := s.delta.1
    grind
  let M := PPT.Finite.moment (1-s.δ) (root (1-s.δ))
  have hM0 : 1 ≤ M := hM
  have r0 := hr.lowerRadius
  have hn1 : M ≤ M*(1+11*r*r) := by
    have H := mul_nonneg (mul_nonneg (show (0:R)≤11 by grind) (show (0:R)≤M by grind)) (mul_nonneg r0 r0)
    grind
  have hn2 : (1:R) ≤ root (M*(1+11*r*r)) := by
    apply PPT.Finite.of_sq (nn _)
    rw [sq _ (by grind)]
    grind
  have hj0 : (1:R)≤detJ5 s.δ r M (root (m2 s)) (root (root (1-s.δ))) := by
    unfold detJ5
    have H : 0 ≤ (1+14/5*r)*(11/10*s.δ*root M + 2*root (m2 s)/(5*root (root (1-s.δ))))^2/3 :=
      PPT.Finite.nn_div (mul_nonneg (show (0:R)≤1+14/5*r by grind) sq_nonneg)
        (show (0:R)<3 by grind)
    grind
  have hf : (0:R)≤detPrice5 (detJ5 s.δ r M (root (m2 s)) (root (root (1-s.δ)))) := by
    unfold detPrice5
    have H := mul_le_mul_of_nonneg_left hj0 (show (0:R)≤(5/3:R)^3 by grind)
    grind
  have hn : (0:R)≤ev (detPrice5 (detJQ5 b)) := le_trans hf hp'
  have H := mul_le_mul_of_nonneg_right h.beta5.le hn
  have K := mul_le_mul_of_nonneg_left hp' s.beta.1
  have P := hr.pressure
  grind

#print axioms Local.radius5
#print axioms Local.detJ_bound
#print axioms Local.det_test
#print axioms Local.reject_det5
end
end PPT.Five


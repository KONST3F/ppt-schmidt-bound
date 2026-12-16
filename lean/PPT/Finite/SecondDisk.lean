import PPT.Finite.FirstDisk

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
open Roots
variable {d v : Nat} {b : Box} {s : Controls R d v}

def tailT (D β e : R) := by
  classical
  exact if β = 0 then D else smaller D (root ((1-β)*e/β))

def tailQ (d v : Nat) (b : Box) :=
  if b.b0 = 0 then (d:Rat) else min (d:Rat) (hi ((1-b.b0)*eQ d v b/b.b0))

def margin (a k δ x : R) := 2-δ-(2+1/k)*a*a-(1+k)*x*x
def threshold (D k T : R) := 2*(D-1)+(1+k)*T*T

/-- Only the balanced six-dimensional case needs the second chart. -/
def SecondBound (s : Controls R d v) : Prop :=
  let D := (d:R)
  let T := tailT D s.β (s.m*s.m-s.x*s.x)
  d = 6 → v = 0 →
    ∀ a k Q ρ : R, 0 < a → a ≤ 7/10 → 0 < k → 0 < Q → 0 < ρ →
      threshold D k T ≤ Q → ρ*Q ≤ margin a k s.δ s.x →
      let off := (root (majorK D s.δ)+(1+k)*s.x*T)/Q
      room s*(D*ρ)^2 ≤ diskCost D s.δ s.β a ρ off (s.β*off*off) none

theorem Local.tail_bound (h : Local s b) :
    Bound (tailT (d:R) s.β (s.m*s.m-s.x*s.x)) (ev (tailQ d v b)) := by
  obtain ⟨hl,hh,hu,hv⟩ := h.beta
  have hD := six (R := R) h.dim
  have hdn := same (show (0:R) ≤ d by grind)
  unfold tailT tailQ
  by_cases hb : b.b0 = 0
  · rw [ite_eq_left hb,ev_nat]
    split
    · exact hdn
    · have h' (x : R) (hx : 0 ≤ x) : Bound (smaller (d:R) x) (d:R) := by
        unfold smaller
        split <;> constructor <;> grind
      exact h' _ (nn _)
  · have hb' : (0:R) < ev b.b0 := ev_pos (by have := h.outer.beta.1; grind)
    rw [ite_eq_right hb,ite_eq_right (show s.β ≠ 0 by grind),ev_min,ev_nat]
    have hc : Bound (1-s.β) (1-ev b.b0) := ⟨by grind,by grind⟩
    have he : Bound ((1-s.β)*(s.m*s.m-s.x*s.x)/s.β) (ev ((1-b.b0)*eQ d v b/b.b0)) := by
      simpa using (hc.mul h.remainder).div hb' hh
    exact hdn.min (hi_bound he)

theorem Local.second (h : Local s b) (ht : 0 < tQ b) (hs : SecondBound s)
    (hd : d = 6) (hv : v = 0) (i j : Nat)
    (hc : secondDisk d b.b0 b.b1 b.q (eQ d v b) (yQ d v b) (budgetQ d v b) i j = true) :
    False := by
  let D := (d:Rat)
  let a := (i:Rat)/100
  let k := (j:Rat)/10
  let y := yQ d v b
  let t := tailQ d v b
  let T := tailT (d:R) s.β (s.m*s.m-s.x*s.x)
  let H := margin a k b.q y
  let Q := max 32 (threshold D k t)
  let ρ := H/Q
  let ofQ := (hi (majorK D b.q)+(1+k)*y*t)/Q
  let o := (root (majorK (d:R) s.δ)+(1+ev k)*s.x*T)/ev Q
  have hdisk : (decide (0 < k ∧ 0 < H) &&
      disk D b.q b.b1 (budgetQ d v b) a ρ ofQ (b.b1*ofQ*ofQ) none) = true := hc
  rw [Bool.and_eq_true,decide_eq_true_eq] at hdisk
  have hk := ev_pos (R := R) hdisk.1.1
  have hQ : 0 < (ev Q:R) := ev_pos (by unfold Q; rw [Rat.max_def]; split <;> grind)
  have hD := six (R := R) h.dim
  have hD' : (0:R) ≤ ev D := by unfold D; rw [ev_nat]; grind
  have hb : Bound s.β (ev b.b1) := ⟨s.beta.1,h.beta.2.2.1⟩
  have hy : Bound s.x (ev y) := h.traces.2
  have hk1 := same (show 0 ≤ 1+(ev k:R) by grind)
  have hT : Bound T (ev t) := h.tail_bound
  have ho : Bound o (ev ofQ) := by
    have he := ((hi_bound h.majorK_bound).add ((hk1.mul hy).mul hT)).scale hQ
    simpa [o,ofQ,D] using he
  have hw : Bound (s.β*o*o) (ev (b.b1*ofQ*ofQ)) := by simpa using (hb.mul ho).mul ho
  refine disk_contradiction hD' h.parameter hb (h.room_lower ht) ho hw ?_ hdisk.2 ?_
  · intro l hl; contradiction
  · intro ha ha' hρ
    have hQ' : threshold (d:R) (ev k) T ≤ ev Q := by
      have hh := ((hk1.mul hT).mul hT).le
      have hth : threshold D k t ≤ Q := by unfold Q; rw [Rat.max_def]; split <;> grind
      have he := ev_le (R := R) hth
      simp [threshold,D] at he
      unfold threshold
      grind
    have hmargin : (ev ρ:R) * ev Q ≤ margin (ev a) (ev k) s.δ s.x := by
      have hh := ((hk1.mul hy).mul hy).le
      have := h.parameter.le
      unfold ρ
      rw [ev_div,Field.div_mul_cancel (show (ev Q:R) ≠ 0 by grind)]
      simp [H,margin]
      grind
    have hh := hs hd hv (ev a) (ev k) (ev Q) (ev ρ) ha ha' hk hQ hρ hQ' hmargin
    simpa [D,o,T] using hh

end
end PPT.Finite

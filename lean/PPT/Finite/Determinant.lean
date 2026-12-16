import PPT.Finite.Pressure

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

open Roots
variable [Roots R]
variable {d v : Nat} {b : Box} {s : Controls R d v}

def mixedRadius (D e δ : R) := smaller (root e/D) (root (δ/(2*D)))
def radiusQ (d : Nat) (e q : Rat) := min (hi e/(d:Rat)) (hi (q/(2*d)))

def majorJ (D r M δ m t : R) :=
  root (M*(1+11*r*r)) + (1+14/5*r)*(11/10*δ*root M + 2*m/D/t)^2/(D-2)

def majorJQ (D r M q m t : Rat) :=
  hi (M*(1+11*r*r)) + (1+14/5*r)*(11/10*q*hi M + 2*m/D/lo t)^2/(D-2)

def price (d : Nat) (J : R) :=
  let D := (d:R)
  (D/(D-2))^(d-2)*J-((D-2)/D)^2

/-- The determinant inequality using the trace budget and unrounded roots. -/
def DeterminantBound (s : Controls R d v) : Prop :=
  let r := mixedRadius (d:R) (s.m*s.m-s.x*s.x) s.δ
  let t := root (1-s.δ)
  room s ≤ 2*s.β*price d (majorJ (d:R) r (PPT.Finite.moment (1-s.δ) t) s.δ s.m (root t))

theorem Local.radius (h : Local s b) :
    Bound (mixedRadius (d:R) (s.m*s.m-s.x*s.x) s.δ) (ev (radiusQ d (eQ d v b) b.q)) := by
  have hD := six (R := R) h.dim
  have hs : Bound (s.δ/(2*(d:R))) (ev (b.q/(2*(d:Rat)))) := by
    simpa using h.parameter.scale (show 0 < 2*(d:R) by grind)
  simp [mixedRadius,radiusQ]
  exact ((hi_bound h.remainder).scale (by grind)).min (hi_bound hs)

theorem Local.mixedJ (h : Local s b) (ht : 0 < tQ b) (htt : 0 < lo (tQ b)) :
    Bound (majorJ (d:R) (mixedRadius (d:R) (s.m*s.m-s.x*s.x) s.δ)
      (PPT.Finite.moment (1-s.δ) (root (1-s.δ))) s.δ s.m (root (root (1-s.δ))))
      (ev (majorJQ (d:Rat) (radiusQ d (eQ d v b) b.q) (MQ b) b.q (mQ d b) (tQ b))) := by
  have hD := six (R := R) h.dim
  have r := h.radius
  let rQ := radiusQ d (eQ d v b) b.q
  let r0 := mixedRadius (d:R) (s.m*s.m-s.x*s.x) s.δ
  have hm := h.moment ht
  have hh : Bound (PPT.Finite.moment (1-s.δ) (root (1-s.δ))*(1+11*r0*r0)) (ev (MQ b*(1+11*rQ*rQ))) := by
    simp
    exact hm.mul ((same (by grind)).add (((same (by grind)).mul r).mul r))
  have hl := lo_bound (show 0 ≤ tQ b by grind) h.lowRoot.le
  have hJ := ((same (show (0:R) ≤ 1 by grind)).add
    ((same (show (0:R) ≤ 14/5 by grind)).mul r))
  have hdelta := ((same (show (0:R) ≤ 11/10 by grind)).mul h.parameter).mul (hi_bound hm)
  have he := (((same (show (0:R) ≤ 2 by grind)).mul h.majorant.2).scale
    (show (0:R) < d by grind)).div (ev_pos htt) hl.le
  simp [majorJ,majorJQ]
  exact (hi_bound hh).add ((hJ.mul (hdelta.add he).sq).scale (by grind))

omit [Roots R] in
theorem price_mono {a t : R} (hd : 6 ≤ d) (hat : a ≤ t) : price d a ≤ price d t := by
  have hD := six (R := R) hd
  have h1 := nn_div (show 0 ≤ (d:R) by grind) (show 0 < (d:R)-2 by grind)
  have hp (n : Nat) : 0 ≤ ((d:R)/(d-2))^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; grind
    | succ n ih => rw [Semiring.pow_succ]; exact mul_nonneg ih h1
  have := mul_le_mul_of_nonneg_left hat (hp (d-2))
  unfold price
  grind

theorem Local.determinant (h : Local s b) (ht : 0 < tQ b)
    (hr : 0 < budgetQ d v b) (hs : DeterminantBound s)
    (hc : PPT.Finite.determinant d b.q b.b1 (mQ d b) (eQ d v b) (tQ b) (MQ b)
      (budgetQ d v b) = true) : False := by
  let J := majorJQ (d:Rat) (radiusQ d (eQ d v b) b.q) (MQ b) b.q (mQ d b) (tQ b)
  have hb : 0 < lo (tQ b) ∧ 2*b.b1*price d J < budgetQ d v b := of_decide_eq_true hc
  have he := price_mono h.dim (h.mixedJ ht hb.1).le
  have htest := ev_lt (R := R) hb.2
  have hlo := h.room_lower ht
  have hpos := ev_pos (R := R) hr
  have hβ := s.beta.1; have hβ' := h.beta.2.2.1
  have h2 : (2:R)*ev b.b1*price d (ev J) < room s := by
    apply lt_of_lt_of_le _ hlo
    simpa [price] using htest
  let j := majorJ (d:R) (mixedRadius (d:R) (s.m*s.m-s.x*s.x) s.δ)
    (PPT.Finite.moment (1-s.δ) (root (1-s.δ))) s.δ s.m (root (root (1-s.δ)))
  change room s ≤ 2*s.β*price d j at hs
  by_cases hn : 0 ≤ price d j
  · have hm := mul_le_mul_of_nonneg_right hβ' hn
    have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ (ev b.b1:R) by grind)
    change ev b.b1 * price d j ≤ (ev b.b1:R) * price d (ev J) at hu
    grind
  · have := mul_nonpos_of_nonneg_of_nonpos hβ (show price d j ≤ 0 by grind)
    grind

end
end PPT.Finite

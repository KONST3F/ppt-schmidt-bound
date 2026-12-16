import Std

/-!
# Scalar parameters in the large-dimension argument

Everything is written without division. The normalized variables are
`x = 1/d`, `a = α`, `β = 1-b`, `μ = |tr D|/d`, `r = |Im tr D|/d`.
The argument is valid in any linearly ordered commutative ring in which
the hypotheses make sense; in particular it applies over the reals.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Cancellation for a positive multiplier. -/
theorem cancel_pos {p b c : R} (hp : 0 < p) (h : p*b ≤ p*c) : b ≤ c := by
  apply Classical.byContradiction
  intro hn
  have := mul_lt_mul_of_pos_left (show c < b by grind) hp
  grind

/-- Order reflection of squaring with nonnegative upper bound. -/
theorem of_sq {b c : R} (hc : 0 ≤ c) (h : b^2 ≤ c^2) : b ≤ c := by
  apply Classical.byContradiction
  intro hn
  have := mul_pos (show 0 < b-c by grind) (show 0 < b+c by grind)
  grind

/-- Order preservation of squaring from a nonnegative lower bound. -/
theorem to_sq {b c : R} (hb : 0 ≤ b) (h : b ≤ c) : b^2 ≤ c^2 := by
  have := mul_nonneg (show 0 ≤ c-b by grind) (show 0 ≤ c+b by grind)
  grind

theorem product_le {b c y z : R} (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hbc : b ≤ c) (hyz : y ≤ z) : b*y ≤ c*z := by
  have := mul_le_mul_of_nonneg_left hyz hb
  have := mul_le_mul_of_nonneg_right hbc hz
  grind

/-- The normalized trace-square surplus after separating the leading row. -/
def surplus (x c β a : R) : R :=
  (1-β)*(1-3*β)*(1-x+a*x)^2 + 2*β - β^2 - c

/-- Exact elementary bound on `c = (1-x)/(1+x)`. -/
theorem c_range {x c : R} (hx : 0 < x) (h32 : 32*x ≤ 1) (hc : c*(1+x) = 1-x) :
    31 ≤ 33*c ∧ c ≤ 1 := by
  have hp : 0 < 1+x := by grind
  constructor
  · apply cancel_pos hp
    grind
  · apply cancel_pos hp
    grind

/-- A crude weight bound from `c ≤ b²+β²`, `c ≤ b`. -/
theorem weight_bound {x c β : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (hc : c*(1+x) = 1-x) (hβ : 0 ≤ β) (hb : c ≤ 1-β)
    (hs : c ≤ (1-β)^2 + β^2) : 31*β ≤ 1 := by
  have hcr := (c_range hx h32 hc).1
  have := mul_le_mul_of_nonneg_right hb hβ
  have := mul_le_mul_of_nonneg_right hcr hβ
  grind

private theorem k_bound {c β : R} (hcr : 31 ≤ 33*c) (hc1 : c ≤ 1)
    (hβ : 0 ≤ β) (h31 : 31*β ≤ 1) :
    7*((1-β)*(1-3*β)) ≤ 4*(4*c-2+(1-3*c)*β) := by
  have := mul_le_mul_of_nonneg_right h31 hβ
  have := mul_le_mul_of_nonneg_right hc1 hβ
  grind

private theorem weighted_square {x c β a : R} (hcr : 31 ≤ 33*c) (hc1 : c ≤ 1)
    (hβ : 0 ≤ β) (h31 : 31*β ≤ 1) (hf : 0 ≤ surplus x c β a) :
    7*β ≤ 4*((1-x+a*x)^2-c) := by
  have hK : 0 < (1-β)*(1-3*β) := mul_pos (by grind) (by grind)
  have := mul_le_mul_of_nonneg_right (k_bound hcr hc1 hβ h31) hβ
  unfold surplus at hf
  apply cancel_pos hK
  grind

private theorem baseline_square {x c : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (hc : c*(1+x) = 1-x) : (25-25*x+12*x^2)^2 ≤ 625*c := by
  have hx0 : 0 ≤ x := by grind
  have hx2 := mul_nonneg hx0 hx0
  have hcr := (c_range hx h32 hc).1
  have he : c - (1-x)^2 = c * x^2 := by
    have := congrArg (fun z => z*(1-x)) hc
    grind
  have hdebt : 600*(1-x) + 144*x^2 ≤ 625*c := by
    have hc32 := mul_le_mul_of_nonneg_right h32 (show 0 ≤ c by grind)
    have hxx := mul_le_mul_of_nonneg_right h32 hx0
    grind
  have := mul_le_mul_of_nonneg_right hdebt hx2
  grind

/-- Simultaneous lower bound `α ≥ 0.48/d + (7/8)dβ`.  We compare squares
against `1-x+(12/25)x²`, without adjoining a square root of `c`. -/
theorem alpha_bound {x c β a : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (hc : c*(1+x) = 1-x) (hβ : 0 ≤ β) (h31 : 31*β ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hf : 0 ≤ surplus x c β a) :
    96*x^2 + 175*β ≤ 200*a*x := by
  obtain ⟨hcr,hc1⟩ := c_range hx h32 hc
  have hw := weighted_square hcr hc1 hβ h31 hf
  have ht := baseline_square hx h32 hc
  have hx0 : 0 ≤ x := by grind
  have hx2 := mul_nonneg hx0 hx0
  have hxx := mul_le_mul_of_nonneg_right h32 hx0
  have ha0 := mul_nonneg ha hx0
  have ha' := mul_le_mul_of_nonneg_right ha1 hx0
  have hne : 25-25*x+12*x^2 ≤ 25*(1-x+a*x) := by
    apply of_sq (by grind)
    grind
  have hcomb := mul_le_mul_of_nonneg_right
    (show 25*(1-x+a*x) + (25-25*x+12*x^2) ≤ 50 by grind)
    (show 0 ≤ 25*(1-x+a*x) - (25-25*x+12*x^2) by grind)
  grind

/-- Consequences of the trace and imaginary-part estimates, with weak
endpoints `|μ| ≤ 1/5` and `r ≤ 1/8`. -/
theorem trace_bounds {x c β a μ r : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (hc : c*(1+x) = 1-x) (hβ : 0 ≤ β) (h31 : 31*β ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hμ : 0 ≤ μ)
    (hf : 2*c*(1-β)*μ^2 ≤ surplus x c β a) (hr : 2*r^2 ≤ (1-a)*x) :
    5*μ ≤ 1 ∧ 8*r ≤ 1 := by
  have hcr := (c_range hx h32 hc).1
  have hx0 : 0 ≤ x := by grind
  have ha0 := mul_nonneg ha hx0
  constructor
  · have ha' := mul_le_mul_of_nonneg_right ha1 hx0
    have hs := to_sq (show 0 ≤ 1-x+a*x by grind) (show 1-x+a*x ≤ 1 by grind)
    have hK := mul_nonneg (show 0 ≤ 1-β by grind) (show 0 ≤ 1-3*β by grind)
    have hfs := mul_le_mul_of_nonneg_left hs hK
    have h31' := mul_le_mul_of_nonneg_right h31 hβ
    have hw := product_le (show 0 ≤ (31:R) by grind) (show 0 ≤ 31*(1-β) by grind)
      hcr (show 30 ≤ 31*(1-β) by grind)
    have hm := mul_le_mul_of_nonneg_right hw (mul_nonneg hμ hμ)
    unfold surplus at hf
    apply of_sq (by grind)
    grind
  · apply of_sq (by grind)
    grind

end PPT.Analytic

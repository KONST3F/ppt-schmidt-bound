import PPT.Analytic.Moments
import PPT.Analytic.Power

/-!
# Mixed and tail costs in the scalar cutoff

The exponent is `n = d-2` and `h = 1/n`. The bound below starts with the
unrounded mixed estimate. It does not appeal to a numerical approximation
of an exponential.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The mixed estimate, denominators cleared. The witnesses `A,p` represent
`α^(-1/4)` and `√(M_* (1+11r²))`, respectively. As elsewhere, `m = √M_*`. The choice
`μ = |tr D|/d` uses the intermediate estimate before enlarging the trace
to its upper bound. One may instead use that upper bound divided by `d`,
in which case the corresponding trace inequality is an equality. -/
def Mixed (x a s m μ r C : R) : Prop :=
  ∃ (n : Nat) (h A p : R),
    0 ≤ h ∧ (n : R)*h = 1 ∧ h*(1-2*x) = x ∧
    0 ≤ A ∧ A^2*s = 1 ∧ 0 ≤ p ∧ p^2 = m^2*(1+11*r^2) ∧
    500*(C+(1-2*x)^2) ≤
      (1+2*h)^n * (500*p+h*(5+14*r)*(11*(1-a)*m+20*μ*A)^2)

private theorem fourth_root {a s m A : R} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 < s)
    (hm0 : 0 ≤ m) (hm : 2*a*s*m^2 = 1+a) (hA : A^2*s = 1) : A ≤ m := by
  apply of_sq hm0
  apply cancel_pos (mul_pos ha hs)
  have := congrArg (fun z => z*a) hA
  grind

private theorem leading_mixed {r m p : R} (hr : 0 ≤ r) (hr8 : 8*r ≤ 1)
    (hm : 0 ≤ m) (hp : p^2 = m^2*(1+11*r^2)) : 100*p ≤ 109*m := by
  have he := to_sq (show 0 ≤ 8*r by grind) hr8
  have hmm := mul_nonneg hm hm
  have := mul_le_mul_of_nonneg_right he (mul_nonneg hm hm)
  apply of_sq (by grind)
  grind

private theorem trailing_mixed {x a m r μ h A : R} (h32 : 32*x ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hm : 0 ≤ m) (hr : 0 ≤ r) (hr8 : 8*r ≤ 1)
    (hμ : 0 ≤ μ) (hμ5 : 5*μ ≤ 1) (hh : 0 ≤ h) (hhx : h*(1-2*x) = x)
    (hA : 0 ≤ A) (hAm : A ≤ m) :
    0 ≤ h*(5+14*r)*(11*(1-a)*m+20*μ*A)^2 ∧
    h*(5+14*r)*(11*(1-a)*m+20*μ*A)^2 ≤ 1620*x*m^2 := by
  have hax := mul_nonneg (show 0 ≤ a by grind) hm
  have ham := mul_nonneg (show 0 ≤ 1-a by grind) hm
  have hμA := mul_nonneg hμ hA
  have hμm := mul_le_mul_of_nonneg_right hμ5 hA
  have hbr : 0 ≤ 11*(1-a)*m+20*μ*A := by grind
  have hsq := to_sq hbr (show 11*(1-a)*m+20*μ*A ≤ 15*m by grind)
  have hh0 := mul_nonneg hh (show 0 ≤ 5+14*r by grind)
  constructor
  · have := mul_nonneg hh0 (mul_nonneg hbr hbr)
    grind
  · have hhh := mul_le_mul_of_nonneg_right h32 hh
    have hh15 : 15*h ≤ 16*x := by grind
    have htr := product_le (show 0 ≤ 15*h by grind) (show 0 ≤ (27:R) by grind)
      hh15 (show 4*(5+14*r) ≤ 27 by grind)
    have htr2 := mul_le_mul_of_nonneg_right htr (mul_nonneg hm hm)
    have := mul_le_mul_of_nonneg_left hsq hh0
    grind

/-- Rounding the mixed estimate gives `C ≤ 8.1 √M_* + 24 M_*/d`. -/
theorem mixed_bound {x a s m μ r C : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 < s) (hm0 : 0 ≤ m)
    (hm : 2*a*s*m^2 = 1+a) (hμ : 0 ≤ μ) (hμ5 : 5*μ ≤ 1)
    (hr : 0 ≤ r) (hr8 : 8*r ≤ 1) (hb : Mixed x a s m μ r C) :
    10*C ≤ 81*m + 240*x*m^2 := by
  obtain ⟨n,h,A,p,hh,hn,hhx,hA,hA2,hp,hp2,hC⟩ := hb
  have hAm := fourth_root ha ha1 hs hm0 hm hA2
  have hp1 := leading_mixed hr hr8 hm0 hp2
  obtain ⟨ht0,ht⟩ := trailing_mixed h32 ha ha1 hm0 hr hr8 hμ hμ5 hh hhx hA hAm
  have hbound := power_ceiling n hh hn
  have hupper := mul_le_mul_of_nonneg_right
    (show 100*(1+2*h)^n ≤ 739 by grind)
    (show 0 ≤ 500*p+h*(5+14*r)*(11*(1-a)*m+20*μ*A)^2 by grind)
  have hdrop := mul_nonneg (show 0 ≤ 1-2*x by grind) (show 0 ≤ 1-2*x by grind)
  have hxmm := mul_nonneg (show 0 ≤ x by grind) (mul_nonneg hm0 hm0)
  grind

/-- Joint budget for the mixed and tail terms: strictly less than `1.04`. -/
theorem tail_bound {x β m C : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (hβ : 0 ≤ β) (hm0 : 0 ≤ m)
    (h1 : 7*β*m ≤ 8*x) (h2 : 329*β*x*m^2 ≤ 96*x)
    (hC : 10*C ≤ 81*m+240*x*m^2) :
    200*β*C + 739*β^2*m^2 < 104 := by
  have hβm := mul_nonneg hβ hm0
  have hs := to_sq (show 0 ≤ 7*β*m by grind) h1
  have hxx := mul_le_mul_of_nonneg_right h32 (show 0 ≤ x by grind)
  have := mul_le_mul_of_nonneg_right hC hβ
  grind

end PPT.Analytic

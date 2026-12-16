import Std

/-!
# An elementary power ceiling

The degree-eight majorant below avoids logarithms, exponentials and any
floating-point evaluation.  Its derivative minus twice the polynomial is
`16 * x^7 * (1 - x)`.  We only use the algebraic tangent inequality on each
monomial; in particular this module needs neither calculus nor completeness.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem pow_nn {x : R} (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; grind
  | succ k ih => rw [Semiring.pow_succ]; exact mul_nonneg ih hx

private theorem tangent {x h : R} (hx : 0 ≤ x) (hh : 0 ≤ h) (k : Nat) :
    x ^ (k + 1) + ((k : R) + 1) * x ^ k * h ≤ (x+h) ^ (k+1) := by
  induction k with
  | zero =>
    rw [Semiring.natCast_zero, Semiring.pow_zero]
    grind
  | succ k ih =>
    have hk : 0 ≤ (k : R) := natCast_nonneg
    have h1 := mul_le_mul_of_nonneg_right ih (show 0 ≤ x+h by grind)
    have h2 := mul_nonneg (mul_nonneg (show 0 ≤ (k : R)+1 by grind) (pow_nn hx k))
      (mul_nonneg hh hh)
    rw [Semiring.pow_succ x (k+1), Semiring.pow_succ (x+h) (k+1), Semiring.natCast_succ]
    rw [Semiring.pow_succ x k] at h1 ⊢
    grind

private def majorant (x : R) : R :=
  945 + 1890*x + 1890*x^2 + 1260*x^3 + 630*x^4 + 252*x^5 +
    84*x^6 + 24*x^7 + 8*x^8

private theorem majorant_step {x h : R} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hh : 0 ≤ h) :
    majorant x * (1+2*h) ≤ majorant (x+h) := by
  have t2 := tangent hx hh 1
  have t3 := tangent hx hh 2
  have t4 := tangent hx hh 3
  have t5 := tangent hx hh 4
  have t6 := tangent hx hh 5
  have t7 := tangent hx hh 6
  have t8 := tangent hx hh 7
  have hrem := mul_nonneg (mul_nonneg (pow_nn hx 7) hh) (show 0 ≤ 1-x by grind)
  unfold majorant
  grind

private theorem majorant_iterate {h : R} (hh : 0 ≤ h) (k : Nat)
    (hk : (k : R) * h ≤ 1) : 945 * (1+2*h)^k ≤ majorant ((k : R) * h) := by
  induction k with
  | zero =>
    rw [Semiring.natCast_zero, Semiring.pow_zero]
    unfold majorant
    grind
  | succ k ih =>
    rw [Semiring.natCast_succ] at hk ⊢
    have hk' : (k : R)*h ≤ 1 := by grind
    have hiter := mul_le_mul_of_nonneg_right (ih hk') (show 0 ≤ 1+2*h by grind)
    have hstep := majorant_step (mul_nonneg natCast_nonneg hh) hk' hh
    rw [Semiring.pow_succ]
    have he : ((k : R) + 1)*h = (k : R)*h+h := by grind
    rw [he]
    grind

/-- For `h = 1/n`, the dimension-dependent factor `(1 + 2/n)^n` is below
`739/100`. The paper takes `n = d-2`. -/
theorem power_ceiling (n : Nat) {h : R} (hh : 0 ≤ h) (hn : (n : R)*h = 1) :
    100 * (1 + 2*h)^n < 739 := by
  have hiter := majorant_iterate hh n (by grind)
  rw [hn] at hiter
  unfold majorant at hiter
  grind

end PPT.Analytic

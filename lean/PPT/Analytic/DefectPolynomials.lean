import PPT.Analytic.Sums
import PPT.Bridge.Harmonics

/-!
# Paired powers for the determinant concentration argument

This module proves the finite, denominator-safe part of the logarithm
comparison. There is no invocation of logarithms, exponentials, or
a limit theorem. The two components are the even and odd polynomials
in the real angular perturbation.
-/

namespace PPT.Analytic.DefectConcentration

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem field_product_power (a b : R) (n : Nat) :
    (a*b)^n = a^n*b^n := by
  induction n with
  | zero => simp [Semiring.pow_zero,Semiring.one_mul]
  | succ n ih =>
    simp only [Semiring.pow_succ,ih]
    grind

def split (a b : R) : Nat → R × R
  | 0 => (1,0)
  | n+1 => let z := split a b n
           (a*z.1+b*z.2,b*z.1+a*z.2)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem split_id (a b : R) (n : Nat) :
    (a+b)^n = (split a b n).1+(split a b n).2 ∧
    (a-b)^n = (split a b n).1-(split a b n).2 := by
  induction n with
  | zero => simp [split,Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ,ih.1,ih.2]
    simp only [split]
    grind

theorem split_nn {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : Nat) :
    0 ≤ (split a b n).1 ∧ 0 ≤ (split a b n).2 := by
  induction n with
  | zero => simp only [split]; grind
  | succ n ih =>
    simp only [split]
    have := mul_nonneg ha ih.1
    have := mul_nonneg hb ih.2
    have := mul_nonneg hb ih.1
    have := mul_nonneg ha ih.2
    grind

theorem split_mono {a A b B : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ A) (hB : b ≤ B) (n : Nat) :
    (split a b n).1 ≤ (split A B n).1 ∧ (split a b n).2 ≤ (split A B n).2 := by
  induction n with
  | zero => simp only [split]; grind
  | succ n ih =>
    obtain ⟨hl,hr⟩ := split_nn (show 0 ≤ A by grind) (show 0 ≤ B by grind) n
    have hi := PPT.Analytic.product_le ha hl hA ih.1
    have hj := PPT.Analytic.product_le hb hr hB ih.2
    have hk := PPT.Analytic.product_le hb hl hB ih.1
    have hm := PPT.Analytic.product_le ha hr hA ih.2
    simp only [split]
    grind

/-- The factor 1/(n+2) has no zero denominator; factoring out the
common t² leaves a nonnegative monomial times the even/odd polynomials. -/
def evenTerm (p w t : R) (n : Nat) :=
  t^n / ((n:R)+2) * (split (p*t) w (n+2)).1

def oddTerm (p w t : R) (n : Nat) :=
  t^n / ((n:R)+2) * (split (p*t) w (n+2)).2

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem term_sum_difference (p w t : R) (n : Nat) (hn : (n:R)+2 ≠ 0) :
    2*t^2*((n:R)+2)*evenTerm p w t n =
      (p*t^2+t*w)^(n+2)+(p*t^2-t*w)^(n+2) ∧
    2*t^2*((n:R)+2)*oddTerm p w t n =
      (p*t^2+t*w)^(n+2)-(p*t^2-t*w)^(n+2) := by
  have hp : p*t^2+t*w = t*(p*t+w) := by grind
  have hm : p*t^2-t*w = t*(p*t-w) := by grind
  have hdiv := Field.div_mul_cancel (x := t^n) hn
  have ⟨hplus,hminus⟩ := split_id (p*t) w (n+2)
  have h₁ : (p*t^2+t*w)^(n+2) = t^n*t^2*((split (p*t) w (n+2)).1+(split (p*t) w (n+2)).2) := by
    calc
      _ = (t*(p*t+w))^(n+2) := congrArg (fun z : R => z^(n+2)) hp
      _ = t^(n+2)*(p*t+w)^(n+2) := field_product_power t (p*t+w) (n+2)
      _ = _ := by rw [hplus,Semiring.pow_add]
  have h₂ : (p*t^2-t*w)^(n+2) = t^n*t^2*((split (p*t) w (n+2)).1-(split (p*t) w (n+2)).2) := by
    calc
      _ = (t*(p*t-w))^(n+2) := congrArg (fun z : R => z^(n+2)) hm
      _ = t^(n+2)*(p*t-w)^(n+2) := field_product_power t (p*t-w) (n+2)
      _ = _ := by rw [hminus,Semiring.pow_add]
  rw [h₁,h₂]
  unfold evenTerm oddTerm
  generalize hs : split (p*t) w (n+2) = S
  clear h₁ h₂ hs hplus hminus hp hm
  constructor
  · calc
      _ = 2*t^2*(t^n/((n:R)+2)*((n:R)+2))*S.1 := by grind
      _ = _ := by rw [hdiv]; grind
  · calc
      _ = 2*t^2*(t^n/((n:R)+2)*((n:R)+2))*S.2 := by grind
      _ = _ := by rw [hdiv]; grind

private theorem powers_nn_mono {t T : R} (ht : 0 ≤ t) (hT : t ≤ T) (n : Nat) :
    0 ≤ t^n ∧ t^n ≤ T^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih =>
    simp only [Semiring.pow_succ]
    exact ⟨mul_nonneg ih.1 ht, PPT.Analytic.product_le ih.1 (show 0 ≤ T by grind) ih.2 hT⟩

private theorem factor_nn_mono {t T : R} (ht : 0 ≤ t) (hT : t ≤ T) (n : Nat) :
   0 ≤ t^n / ((n:R)+2) ∧ t^n/((n:R)+2) ≤ T^n/((n:R)+2) := by
  have hn := natCast_nonneg (R:=R) (a:=n)
  have hp : 0 < (n:R)+2 := by grind
  have hd : (n:R)+2 ≠ 0 := by grind
  have h := Field.mul_inv_cancel hd
  have hi : 0 ≤ ((n:R)+2)⁻¹ := by
    apply PPT.Analytic.cancel_pos hp
    grind
  obtain ⟨hl,hr⟩ := powers_nn_mono ht hT n
  simp only [Field.div_eq_mul_inv]
  exact ⟨mul_nonneg hl hi,mul_le_mul_of_nonneg_right hr hi⟩

theorem terms_mono {p w t T : R} (hp : 0 ≤ p) (hw : 0 ≤ w) (ht : 0 ≤ t) (hT : t ≤ T)
    (n : Nat) :
    evenTerm p w t n ≤ evenTerm p w T n ∧ oddTerm p w t n ≤ oddTerm p w T n := by
  obtain ⟨ha,hb⟩ := factor_nn_mono ht hT n
  obtain ⟨hl,hr⟩ := split_nn (mul_nonneg hp (show 0 ≤ T by grind)) hw (n+2)
  obtain ⟨hu,hv⟩ := split_mono (mul_nonneg hp ht) hw
    (mul_le_mul_of_nonneg_left hT hp) (le_refl _) (n+2)
  exact ⟨PPT.Analytic.product_le ha hl hb hu,PPT.Analytic.product_le ha hr hb hv⟩

/-- Finite approximants to the even and odd portions of the normalized
log reciprocal, omitting the constant even term p. -/
def truncatedEven (N : Nat) (p w t : R) :=
  PPT.Analytic.total (List.range N) (fun n => evenTerm p w t n)
def truncatedOdd (N : Nat) (p w t : R) :=
  PPT.Analytic.total (List.range N) (fun n => oddTerm p w t n)

theorem truncated_mono (N : Nat) {p w t T : R}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (ht : 0 ≤ t) (hT : t ≤ T) :
    truncatedEven N p w t ≤ truncatedEven N p w T ∧
    truncatedOdd N p w t ≤ truncatedOdd N p w T := by
  exact ⟨PPT.Analytic.total_mono _ (fun n _ => (terms_mono hp hw ht hT n).1),
    PPT.Analytic.total_mono _ (fun n _ => (terms_mono hp hw ht hT n).2)⟩

/-- The modified spectral point with defect q has strictly positive
resolvent modulus. The paired case uses nonnegative a, s and y. -/
theorem defect_den_pos {q u a s y : R}
    (hq : 0 ≤ q) (hq1 : q < 1) (hu1 : u ≤ 1)
    (hs : 0 ≤ s) (hangle : a^2+s^2 = 1)
    (hyq : 2*y^2 = q*(1-u)) :
    0 < 1-q*s^2*u-2*a*s*y := by
  have hsq := sq_nonneg (a := a-s*y)
  have hx : 0 < 2-q*(1+u) := by
    have := mul_le_mul_of_nonneg_left (show 1+u ≤ 2 by grind) hq
    grind
  by_cases hs' : 0 < s
  · have := mul_pos hx (mul_pos hs' hs')
    have := congrArg (fun z : R => z*s^2) hyq
    grind
  · have hzero : s = 0 := by grind
    rw [hzero]
    grind

/-- Pairing opposite angles allows the exponential numerator to be
dropped once its positive factor b lies in [1,z/v].
The ratio condition is denominator-cleared. -/
theorem drop_numerator_pair {v z b : R} (hv : 0 < v) (hz : 0 < z)
    (hb : 1 ≤ b) (hmax : b*v ≤ z) :
    1/(b*v) + b/z ≤ 1/v + 1/z := by
  have hb' : 0 < b := by grind
  have hs : 0 < b*v := mul_pos hb' hv
  have c₁ := Field.mul_inv_cancel (show b*v ≠ 0 by grind)
  have c₂ := Field.mul_inv_cancel (show z ≠ 0 by grind)
  have c₃ := Field.mul_inv_cancel (show v ≠ 0 by grind)
  apply PPT.Analytic.cancel_pos (mul_pos hs hz)
  simp only [Field.div_eq_mul_inv]
  have hprod := mul_nonneg (show 0 ≤ b-1 by grind) (show 0 ≤ z-b*v by grind)
  have hh1 := congrArg (fun w : R => w*z) c₁
  have hh2 := congrArg (fun z : R => b*b*v*z) c₂
  have hh3 := congrArg (fun w : R => b*z*w) c₃
  have hh4 := congrArg (fun z : R => b*v*z) c₂
  grind

/-- For 0≤h<p≤1, the elementary exponential estimate
`b*(1-h) ≤ 1` is enough: it avoids a logarithm comparison. -/
theorem ratio_from_geometric {p h b : R} (hh : 0 ≤ h) (hp : h < p)
    (hp1 : p ≤ 1) (hb : 0 ≤ b) (hgeom : b*(1-h) ≤ 1) :
    b*(p-h) ≤ p+h := by
  have he := mul_nonneg hh (show 0 ≤ 2-p-h by grind)
  have he' : p-h ≤ (1-h)*(p+h) := by grind
  have := mul_le_mul_of_nonneg_left he' hb
  have := mul_le_mul_of_nonneg_right hgeom (show 0 ≤ p+h by grind)
  grind

/-- Drop the same numerator for both first and second inverse moments. -/
theorem drop_numerator_two {p h b : R} (hh : 0 ≤ h) (hp : h < p) (hp1 : p ≤ 1)
    (hb : 1 ≤ b) (hgeom : b*(1-h) ≤ 1) :
    (1/(b*(p-h)) + b/(p+h) ≤ 1/(p-h)+1/(p+h)) ∧
    (1/(b^2*(p-h)^2) + b^2/(p+h)^2 ≤ 1/(p-h)^2+1/(p+h)^2) := by
  have hmax := ratio_from_geometric hh hp hp1 (show 0 ≤ b by grind) hgeom
  have hv : 0 < p-h := by grind
  have hz : 0 < p+h := by grind
  have hpv := mul_pos hv hv
  have hpz := mul_pos hz hz
  have hbv := PPT.Analytic.to_sq (show (0:R) ≤ 1 by grind) hb
  have hsq := PPT.Analytic.to_sq (mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ p-h by grind)) hmax
  exact ⟨drop_numerator_pair hv hz hb hmax, drop_numerator_pair
    (by grind) (by grind) (by grind) (by grind)⟩

/-- Single-point angular inverse moments increase when one saturates the
total defect budget and puts all defect into the squared radius.
The derivation uses the exact moment identities and no calculus of
fractional powers: 2-h = 2*x²+δ₀ and 1+s² = 2*s²+δ. -/
theorem single_budget {δ δ₀ h x s P Q M : R}
    (hδ : 0 ≤ δ₀) (hδ' : δ₀ ≤ δ) (hh : h ≤ δ₀)
    (hx : 0 < x) (hs : 0 < s) (hX : 2*x^2 = 2-δ₀-h) (hS : s^2 = 1-δ)
    (hP : x*P = 1) (hQ : 2*x^3*Q = 2-h)
    (hM : 2*s^3*M = 1+s^2) :
    s*P ≤ 1 ∧ Q ≤ M := by
  have hst : s ≤ x := PPT.Analytic.of_sq (show 0 ≤ x by grind) (by grind)
  have hP0 : 0 ≤ P := by
    apply PPT.Analytic.cancel_pos hx
    grind
  have hfirst := mul_le_mul_of_nonneg_right hst hP0
  have hss := sq_nonneg (a := s)
  have hxx := sq_nonneg (a := x)
  have hA := mul_le_mul_of_nonneg_left hst (mul_nonneg hss hxx)
  have hS2 := PPT.Analytic.to_sq (show 0 ≤ s by grind) hst
  have hS3 := PPT.Analytic.product_le (show 0 ≤ s by grind) hxx hst hS2
  have hB := PPT.Analytic.product_le hδ (show 0 ≤ x^3 by
    have := mul_nonneg (show 0 ≤ x by grind) hxx
    grind) hδ' (show s^3 ≤ x^3 by grind)
  have hcomp : s^3*(2*x^2+δ₀) ≤ x^3*(2*s^2+δ) := by grind
  have hj : 0 < 2*x^3*s^3 := by
    have xx := mul_pos hx hx
    have ss := mul_pos hs hs
    have := mul_pos (mul_pos (show (0:R)<2 by grind) (mul_pos hx xx)) (mul_pos hs ss)
    grind
  constructor
  · grind
  · apply PPT.Analytic.cancel_pos hj
    have := congrArg (fun z => z*s^3) hQ
    have := congrArg (fun z => z*x^3) hM
    grind

end
end PPT.Analytic.DefectConcentration


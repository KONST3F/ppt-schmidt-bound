import PPT.Analytic.Mode

/-!
# A common parameter for the two Fourier envelopes

Set `t = |Re λ|` and `2 t u = 2-h`. The two expressions that enter
the head estimate are increasing functions of the same scalar `u ≥ 1`.
Clearing the denominator reduces the endpoint argument to convexity of
a quadratic. No derivative-sign argument or floating-point comparison is
used. The variable `q` below denotes the *squared* Cayley modulus.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem eq_cancel {p b c : R} (hp : 0 < p) (h : p*b = p*c) : b = c := by
  apply Std.IsPartialOrder.le_antisymm
  · apply cancel_pos hp
    grind
  · apply cancel_pos hp
    grind

/-- Raw squared cost at parameter `u`. -/
def headValue (u : R) : R := 4*u*(u^2-1)

/-- The squared cost after Fourier subtraction with coefficient `A`. -/
def adjusted (A u : R) : R := (u-1)*(4*u*(u+1)-2*A)

/-- Algebraic identities for a single mode. The hypothesis on `q` is
the explicit modulus formula before cancellation. -/
theorem mode_parameter {l h t b u q : R} (H : Mode l h t b)
    (hl : l < 1) (hu : 2*t*u = 2-h)
    (hq : q*(2-h+2*t) = 2-h-2*t) :
    0 < t ∧ 1 ≤ u ∧ b^2 = headValue u ∧ q*(1+u) = u-1 := by
  obtain ⟨_,hh,hhl,ht,ht2,_,he⟩ := H
  have ht0 : 0 < t := by
    apply Classical.byContradiction
    intro hn
    have hz : t = 0 := by grind
    rw [hz] at ht2
    grind
  have ht1 : 2*t ≤ 2-h := by
    have := sq_nonneg (a := h)
    apply of_sq (by grind)
    grind
  have hone : 1 ≤ u := by apply cancel_pos ht0; grind
  refine ⟨ht0,hone,?_,?_⟩
  · have h2 : 4*t^2*(u^2-1) = 2*l-2*h+h^2 := by
      have hx : 4*(t*t*u^2) = (2-h)^2 := by rw [←hu]; grind
      grind
    have := congrArg (fun z => z*(2-h)) h2
    have := congrArg (fun z => z*4*t^2*(u^2-1)) hu
    apply eq_cancel (mul_pos ht0 (mul_pos ht0 ht0))
    unfold headValue
    grind
  · have := congrArg (fun z => z*q) hu
    apply eq_cancel ht0
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Exact cancellation in the sharpened Fourier cost. -/
theorem adjusted_identity {u q : R} (A : R) (hq : q*(1+u) = u-1) :
    4*(1+q)*adjusted A u =
      headValue u*(4*(1+q)-A*(1-q)^2) := by
  unfold adjusted headValue
  grind

/-- The endpoint test for `u² ≤ U²`, in denominator-cleared form. The
first endpoint is `h=0`, the second is `h=δ`. -/
theorem envelope_quadratic {δ h U : R} (hh : 0 ≤ h) (hhδ : h ≤ δ)
    (h0 : 2 ≤ (2-δ)*U^2) (h1 : (2-δ)^2 ≤ 4*(1-δ)*U^2) :
    (2-h)^2 ≤ 2*(2-δ-h)*U^2 := by
  by_cases hd : 0 < δ
  · have := mul_le_mul_of_nonneg_right h0 (show 0 ≤ δ-h by grind)
    have := mul_le_mul_of_nonneg_right h1 hh
    have := mul_nonneg (mul_nonneg (show 0 ≤ δ by grind) hh) (show 0 ≤ δ-h by grind)
    apply cancel_pos hd
    grind
  · have hz : h = 0 := by grind
    rw [hz]
    grind

/-- The first endpoint dominates up to `2/3`. -/
theorem first_endpoint {δ U : R} (hδ : 0 ≤ δ) (hsmall : 3*δ ≤ 2)
    (h0 : 2 ≤ (2-δ)*U^2) : (2-δ)^2 ≤ 4*(1-δ)*U^2 := by
  have := mul_nonneg hδ (show 0 ≤ 4-6*δ+δ^2 by
    have := sq_nonneg (a := δ)
    grind)
  have := mul_le_mul_of_nonneg_right h0 (show 0 ≤ 1-δ by grind)
  apply cancel_pos (show 0 < 2-δ by grind)
  grind

/-- The same endpoint comparison bounds the raw and adjusted costs,
as well as the squared Cayley modulus. -/
theorem simultaneous_envelope {l h t b u q δ U Q A : R}
    (H : Mode l h t b) (hld : l ≤ δ) (hd : δ < 1) (hu : 2*t*u = 2-h)
    (hq : q*(2-h+2*t) = 2-h-2*t) (hU : 0 ≤ U) (hQ : Q*(1+U) = U-1)
    (h0 : 2 ≤ (2-δ)*U^2) (h1 : (2-δ)^2 ≤ 4*(1-δ)*U^2) (hA : A ≤ 4) :
    1 ≤ u ∧ u ≤ U ∧ b^2 ≤ headValue U ∧ q ≤ Q ∧
    0 ≤ adjusted A u ∧ adjusted A u ≤ adjusted A U := by
  obtain ⟨ht,h1u,hb,hqu⟩ := mode_parameter H (by grind) hu hq
  obtain ⟨_,hh,hhl,_,ht2,_,_⟩ := H
  have hbig := envelope_quadratic hh (show h ≤ δ by grind) h0 h1
  have huU : u ≤ U := by
    clear hqu hb hq hQ h0 h1
    have := mul_le_mul_of_nonneg_right hld (sq_nonneg (a := U))
    have := congrArg (fun z => z*U^2) ht2
    have hx : 4*(t*t*u^2) = (2-h)^2 := by rw [←hu]; grind
    apply of_sq hU
    apply cancel_pos (mul_pos ht ht)
    apply cancel_pos (show 0 < (4:R) by grind)
    have heq : 4*(t*t*U^2) = 2*(2-l-h)*U^2 := by rw [←ht2]; grind
    rw [hx,heq]
    grind
  have hu0 : 0 ≤ u := by grind
  have hu2 := to_sq (show 0 ≤ (1:R) by grind) h1u
  have hU2 := to_sq hu0 huU
  have hpos : 0 ≤ 4*u*(u+1)-2*A := by grind
  have hinc : 4*u*(u+1)-2*A ≤ 4*U*(U+1)-2*A := by grind
  refine ⟨h1u,huU,?_,?_,?_,?_⟩
  · rw [hb]
    unfold headValue
    have := product_le hu0 (show 0 ≤ U^2-1 by grind) huU (show u^2-1 ≤ U^2-1 by grind)
    grind
  · have := congrArg (fun z => z*(1+U)) hqu
    have := congrArg (fun z => z*(1+u)) hQ
    apply cancel_pos (mul_pos (show 0 < 1+u by grind) (show 0 < 1+U by grind))
    grind
  · exact mul_nonneg (by grind) hpos
  · exact product_le (by grind) (by grind) (by grind) hinc

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Identification at `h=0`: the endpoint produces the first cost and
the second Cayley expression in the manuscript. -/
theorem left_endpoint_values {δ t U Q : R}
    (ht2 : 2*t^2 = 2-δ) (hU : t*U = 1) (hQ : Q*(1+U) = U-1) :
    (2-δ)*U^2 = 2 ∧ headValue U*t^3 = 2*δ ∧ Q*(1+t) = 1-t := by
  constructor
  · rw [←ht2]
    have := congrArg (fun z => z^2) hU
    grind
  constructor
  · unfold headValue
    have := congrArg (fun z => z^3) hU
    have := congrArg (fun z => z*t^2) hU
    grind
  · have := congrArg (fun z => z*t) hQ
    have := congrArg (fun z => z*Q) hU
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Identification at `h=δ`: the second cost and first Cayley expression. -/
theorem right_endpoint_values {δ s U Q : R}
    (hs : s^2 = 1-δ) (hU : 2*s*U = 2-δ) (hQ : Q*(1+U) = U-1) :
    4*(1-δ)*U^2 = (2-δ)^2 ∧
    2*headValue U*s^3 = δ^2*(2-δ) ∧ Q*(1+s)^2 = (1-s)^2 := by
  constructor
  · rw [←hs,←hU]
    grind
  constructor
  · unfold headValue
    have := congrArg (fun z => z^3) hU
    have := congrArg (fun z => z*s^2) hU
    have := congrArg (fun z => z*(2-δ)) hs
    grind
  · have := congrArg (fun z => z*(2*s)) hQ
    have := congrArg (fun z => z*Q) hU
    have := congrArg (fun z => z*Q) hs
    grind

/-- Reassigning all residual mass to the sign of the exceptional mode
is an upper bound. Here `a=√V`, `b²=(p-1)B₁` and
`z²=(p-1)(B₁+B₂)`. -/
theorem sign_reallocation {a b z p B1 B2 : R}
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hp : 1 < p)
    (hB : 0 ≤ B2) (hcap : B1+B2 ≤ (p-1)*a^2)
    (hb2 : b^2 = (p-1)*B1) (hz2 : z^2 = (p-1)*(B1+B2)) :
    (a+b)^2+p*B2 ≤ (a+z)^2 := by
  have hp0 : 0 ≤ p-1 := by grind
  have hpa := mul_nonneg hp0 ha
  have h1 := mul_nonneg hp0 hB
  have hbz : b ≤ z := by apply of_sq hz; grind
  have h2 := mul_le_mul_of_nonneg_left hcap hp0
  have hz1 : z ≤ (p-1)*a := by apply of_sq hpa; grind
  have := mul_le_mul_of_nonneg_right
    (show z+b ≤ 2*(p-1)*a by grind) (show 0 ≤ z-b by grind)
  have he : B2 ≤ 2*a*(z-b) := by
    apply cancel_pos (show 0 < p-1 by grind)
    grind
  grind

end PPT.Analytic

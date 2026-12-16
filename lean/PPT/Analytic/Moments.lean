import PPT.Analytic.Parameters

/-!
# Negative-moment budget and the head alternatives

`s = √α`, `m = √M_*` (thus not the unnormalized trace budget),
and `x = 1/d`. In the head estimate we need only the ordinary,
unsubtracted squared-derivative bound.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Root-ratio estimate derived by squaring. -/
theorem root_ratio {x a s : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (ha : 12*x ≤ 25*a) (hs : 0 ≤ s) (hs2 : s^2 = a) : 47*x ≤ 12*s := by
  have := mul_le_mul_of_nonneg_right h32 (show 0 ≤ x by grind)
  apply of_sq (by grind)
  grind

/-- The nonasymptotic moment estimate `√M_*/d ≤ 13/25`. -/
theorem moment_bound {x a s m : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (ha : 12*x ≤ 25*a) (hs : 0 ≤ s) (hs2 : s^2 = a)
    (hm : 2*a*s*m^2 = 1+a) : 25*m*x ≤ 13 := by
  have hxs := root_ratio hx h32 ha hs hs2
  have ha0 : 0 < a := by grind
  have hs0 : 0 < s := by grind
  have hx0 : 0 ≤ x := by grind
  have has := mul_pos ha0 hs0
  have hax := mul_le_mul_of_nonneg_right h32 (show 0 ≤ a by grind)
  have he := mul_le_mul_of_nonneg_right hxs
    (show 0 ≤ x*(1+a) from mul_nonneg hx0 (by grind))
  have hk := mul_le_mul_of_nonneg_right
    (show 96*x*(1+a) ≤ 203*a by grind) hs
  have hh := congrArg (fun z => z*(x*x)) hm
  apply of_sq (by grind)
  apply cancel_pos has
  grind

/-- `α √M_* ≤ 1` follows from `α ≤ 1`. -/
private theorem moment_alpha {a s m : R} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : 0 < s) (hs2 : s^2 = a) (hm : 2*a*s*m^2 = 1+a) :
    a*m ≤ 1 := by
  have hs1 : s ≤ 1 := by apply of_sq (by grind); grind
  have hh := congrArg (fun z => z*a) hm
  have ha2 := mul_le_mul_of_nonneg_right ha1 ha
  have has := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ s by grind)
  apply of_sq (by grind)
  apply cancel_pos hs
  grind

/-- The two terms needed after multiplication by the weight `β`. -/
theorem weighted_moments {x β a s m : R} (hx : 0 < x)
    (hb : 7*β ≤ 8*a*x) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : 0 < s) (hs2 : s^2 = a) (hxs : 47*x ≤ 12*s)
    (hm0 : 0 ≤ m) (hm : 2*a*s*m^2 = 1+a) :
    7*β*m ≤ 8*x ∧ 329*β*x*m^2 ≤ 96*x := by
  have hx0 : 0 ≤ x := by grind
  constructor
  · have := mul_le_mul_of_nonneg_right hb hm0
    have := mul_le_mul_of_nonneg_right (moment_alpha (by grind) ha1 hs hs2 hm) hx0
    grind
  · have he := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (mul_nonneg hx0 (mul_nonneg hm0 hm0)) (show 0 ≤ s by grind))
    have hh := congrArg (fun z => z*(x*x)) hm
    have hk := mul_le_mul_of_nonneg_right ha1 (mul_nonneg hx0 hx0)
    have htx := mul_le_mul_of_nonneg_right hxs hx0
    apply cancel_pos hs
    grind

/-- Normalized alternatives for the head `Z`. The branch variable `k` is
`p/d`. In the small-defect case `t² = 1 - min(δ,2/3)/2 ≥ 2/3`. In the
large-defect case `v = √V(δ)/d`, `w = √(3.68(p-1)(δ-2/3))/d`. -/
def Head (x a m Z : R) : Prop :=
  ∃ k : R, 0 ≤ k ∧ k ≤ 1 ∧
   ((∃ t : R, 0 ≤ t ∧ 2 ≤ 3*t^2 ∧ Z*t^3 ≤ 2*k*(1-a)*x) ∨
    (∃ v w : R, 0 ≤ v ∧ 0 ≤ w ∧ 3*a ≤ 1 ∧ x ≤ k ∧
      Z ≤ (v+w)^2 ∧
      75*w^2 ≤ 92*(k-x)*x*(1-3*a) ∧
      ((∃ t : R, 0 ≤ t ∧ 2*t^2 = 1+a ∧ v^2*t^3 ≤ 2*(1-a)*x^2) ∨
       v^2 ≤ (1-a)^2*m^2*x^2)))

private theorem small_head {x a k t Z : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hk1 : k ≤ 1) (ht : 0 ≤ t)
    (ht2 : 2 ≤ 3*t^2) (hZ : Z*t^3 ≤ 2*k*(1-a)*x) : 25*Z ≤ 13 := by
  have ht1 : 1 ≤ 2*t := by apply of_sq (by grind); grind
  have h3 := mul_le_mul_of_nonneg_right ht2 ht
  have hax := mul_nonneg (mul_nonneg hk ha) (show 0 ≤ x by grind)
  have hkx := mul_le_mul_of_nonneg_right hk1 (show 0 ≤ x by grind)
  apply cancel_pos (show 0 < t^3 by grind)
  grind

private theorem peak_bound {x a m v : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 ≤ m) (hmx : 25*m*x ≤ 13)
    (hv : 0 ≤ v)
    (hV : (∃ t : R, 0 ≤ t ∧ 2*t^2 = 1+a ∧ v^2*t^3 ≤ 2*(1-a)*x^2) ∨
         v^2 ≤ (1-a)^2*m^2*x^2) : 25*v ≤ 13 := by
  have hx0 : 0 ≤ x := by grind
  rcases hV with ⟨t,ht,ht2,hv2⟩ | hv2
  · have ht1 : 1 ≤ 2*t := by apply of_sq (by grind); grind
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ 2*t^2 by grind) ht
    have hax2 := mul_nonneg ha (mul_nonneg hx0 hx0)
    have hxx := mul_le_mul_of_nonneg_right h32 hx0
    have hvv := mul_le_mul_of_nonneg_right (show 1 ≤ 4*t^3 by grind) (mul_nonneg hv hv)
    apply of_sq (by grind)
    grind
  · have hmx0 := mul_nonneg hm hx0
    have hax := mul_le_mul_of_nonneg_right (show 1-a ≤ 1 by grind) hmx0
    have hmx1 := mul_nonneg (show 0 ≤ 1-a by grind) hmx0
    have hs := to_sq hmx1 (show (1-a)*(m*x) ≤ m*x by grind)
    have he := to_sq (show 0 ≤ 25*m*x by grind) hmx
    apply of_sq (by grind)
    grind

/-- Bounds both head alternatives, without any Fourier improvement. -/
theorem head_bound {x a m Z : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 ≤ m)
    (hmx : 25*m*x ≤ 13) (h : Head x a m Z) : 25*Z ≤ 13 := by
  obtain ⟨k,hk,hk1,hcases⟩ := h
  rcases hcases with ⟨t,ht,ht2,hZ⟩ | ⟨v,w,hv,hw,ha3,hkx,hZ,hw2,hV⟩
  · exact small_head hx h32 ha hk hk1 ht ht2 hZ
  · have hv' := peak_bound hx h32 ha ha1 hm hmx hv hV
    have hw' : 5*w ≤ 1 := by
      have hb := product_le (show 0 ≤ k-x by grind) (show 0 ≤ (1:R) by grind)
        (show k-x ≤ 1 by grind) (show 1-3*a ≤ 1 by grind)
      have := mul_le_mul_of_nonneg_right hb (show 0 ≤ x by grind)
      apply of_sq (by grind)
      grind
    have := to_sq (show 0 ≤ 25*(v+w) by grind) (show 25*(v+w) ≤ 18 by grind)
    grind

end PPT.Analytic

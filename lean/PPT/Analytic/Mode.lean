import PPT.Analytic.Moments
import PPT.Analytic.Sums

/-!
# An alternative raw head estimate, without a derivative test

Here `l = δᵢ`, `h = 1 - |λᵢ|²`, `t = |Re λᵢ|`, and `b` is the
square root of the mean of `|zᵢ²-1|²`. A pointwise formula plus the
ordinary triangle inequality suffice for all dimensions at least 32.
We do not require the sign separation of the Fourier modes, nor the
sharper endpoint interpolation used for the finite certificate.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

variable {I : Type v}

/-- The exact single-mode second moment after clearing the denominator. -/
def Mode (l h t b : R) : Prop :=
  0 ≤ l ∧ 0 ≤ h ∧ h ≤ l ∧ 0 ≤ t ∧ 2*t^2 = 2-l-h ∧ 0 ≤ b ∧
  2*t^3*b^2 = (2*l-2*h+h^2)*(2-h)

private theorem mode_numerator {l h : R} (hh : 0 ≤ h) (hl : h ≤ l) (hl1 : l ≤ 1) :
    (2*l-2*h+h^2)*(2-h) ≤ 4*l := by
  have hh2 := mul_le_mul_of_nonneg_right (show h ≤ 1 by grind) hh
  have hf := sq_nonneg (a := h)
  have := mul_le_mul_of_nonneg_left (show 2-h ≤ 2 by grind)
    (show 0 ≤ 2*l-2*h+h^2 by grind)
  grind

/-- A coarse bound adequate if every defect is at most `2/3`. -/
theorem mode_small {l h t b : R} (H : Mode l h t b) (hl : 3*l ≤ 2) : b^2 ≤ 12*l := by
  obtain ⟨_,hh,hhl,ht,ht2,_,he⟩ := H
  have hn := mode_numerator hh hhl (by grind)
  have ht1 : 1 ≤ 2*t := by apply of_sq (by grind); grind
  have ht3 := mul_le_mul_of_nonneg_right (show 1 ≤ 3*t^2 by grind) ht
  have := mul_le_mul_of_nonneg_right (show 1 ≤ 6*t^3 by grind) (sq_nonneg (a := b))
  grind

/-- The nonexceptional modes after removing a defect above `2/3`. -/
theorem mode_tiny {l h t b : R} (H : Mode l h t b) (hl : 3*l ≤ 1) :
    25*b^2 ≤ 92*l := by
  obtain ⟨_,hh,hhl,ht,ht2,_,he⟩ := H
  have hn := mode_numerator hh hhl (by grind)
  have ht1 : 75 ≤ 92*t := by apply of_sq (by grind); grind
  have ht3 := mul_le_mul_of_nonneg_right (show 2 ≤ 3*t^2 by grind) ht
  have := mul_le_mul_of_nonneg_right (show 25 ≤ 46*t^3 by grind) (sq_nonneg (a := b))
  grind

/-- In the difficult case `h ≥ 1/2` the first numerator factor can
be paid for by a single factor of `t/s`. -/
private theorem mode_first_factor {a s l h t : R} (hs : 0 < s) (hs2 : s^2 = a)
    (hl : l ≤ 1-a) (hhl : h ≤ l) (hh : 1 ≤ 2*h)
    (ht : 0 ≤ t) (ht2 : 2*t^2 = 2-l-h) : (2*l-2*h+h^2)*s ≤ t := by
  have ha := sq_nonneg (a := s)
  have hs0 : 0 ≤ s := by grind
  have hst : s ≤ t := by apply of_sq ht; grind
  by_cases hu : (1-h)^2 ≤ 2*(1-l)
  · have := mul_le_mul_of_nonneg_right (show 2*l-2*h+h^2 ≤ 1 by grind) hs0
    grind
  · have hy := mul_le_mul_of_nonneg_right (show 2*(1-h) ≤ 1 by grind)
      (show 0 ≤ 1-h by grind)
    have hst' : 5*s ≤ 4*t := by apply of_sq (by grind); grind
    have := mul_le_mul_of_nonneg_right (show 4*(2*l-2*h+h^2) ≤ 5 by grind) hs0
    grind

private theorem mode_second_factor {a l h t : R} (ha : 0 < a) (ha1 : a ≤ 1)
    (hl : l ≤ 1-a) (hhl : h ≤ l) (ht2 : 2*t^2 = 2-l-h) :
    (2-h)*a ≤ (1+a)*t^2 := by
  have := mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 1-h-a by grind)
  have := mul_nonneg (show 0 ≤ 1+a by grind) (show 0 ≤ 1-l-a by grind)
  have := congrArg (fun z => z*a) ht2
  grind

/-- A worst mode has either norm at most four, or norm at most `√M_*`.
The disjunction is enough and avoids optimizing in the mode parameters. -/
theorem mode_exceptional {a s m l h t b : R}
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 < s) (hs2 : s^2 = a)
    (hm0 : 0 ≤ m) (hm : 2*a*s*m^2 = 1+a)
    (H : Mode l h t b) (hl : l ≤ 1-a) : b ≤ 4 ∨ b ≤ m := by
  obtain ⟨hl0,hh,hhl,ht,ht2,_,he⟩ := H
  by_cases hhalf : 1 ≤ 2*h
  · right
    have h1 := mode_first_factor hs hs2 hl hhl hhalf ht ht2
    have h2 := mode_second_factor ha ha1 hl hhl ht2
    have hb := sq_nonneg (a := h)
    have hs0 : 0 ≤ s := by grind
    have hp := mul_nonneg (show 0 ≤ 2*l-2*h+h^2 by grind) hs0
    have hq := mul_nonneg (show 0 ≤ 1+a by grind) (sq_nonneg (a := t))
    have hj := product_le hp hq h1 h2
    have ht0 : 0 < t := by
      have hst : s ≤ t := by apply of_sq ht; grind
      grind
    have htt := mul_pos ht0 (mul_pos ht0 ht0)
    have := congrArg (fun z => z*(a*s)) he
    have := congrArg (fun z => z*t^3) hm
    apply of_sq hm0
    apply cancel_pos (mul_pos htt (mul_pos ha hs))
    grind
  · left
    have hn := mode_numerator hh hhl (by grind)
    have ht1 : 1 ≤ 2*t := by apply of_sq (by grind); grind
    have ht3 := mul_le_mul_of_nonneg_right (show 1 ≤ 4*t^2 by grind) ht
    have := mul_le_mul_of_nonneg_right (show 1 ≤ 8*t^3 by grind) (sq_nonneg (a := b))
    apply of_sq (by grind)
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem append_total (L M : List I) (f : I → R) :
    total (L ++ M) f = total L f + total M f := by
  induction L with
  | nil => rw [List.nil_append,total_nil]; grind
  | cons i L ih => rw [List.cons_append,total_cons,total_cons,ih]; grind

private theorem mode_sum {L : List I} {x A B : R} {l b : I → R}
    (hx : 0 < x) (hL : (L.length : R)*x ≤ 1) (hA : 0 ≤ A)
    (h : ∀ i ∈ L, A*(b i)^2 ≤ B*l i) :
    A*(x*total L b)^2 ≤ B*x*total L l := by
  have he := total_mono L (f := fun i => A*(b i)^2) (g := fun i => B*l i) h
  rw [total_scale,total_scale] at he
  have hnn := total_nn L (f := fun i => (b i)^2) (fun _ _ => sq_nonneg)
  have hx0 : 0 ≤ x := by grind
  have := mul_le_mul_of_nonneg_right he hx0
  have := mul_le_mul_of_nonneg_right hL (mul_nonneg hA (mul_nonneg hx0 hnn))
  have := mul_le_mul_of_nonneg_left (sum_squared L b) (mul_nonneg hA (sq_nonneg (a := x)))
  grind

/-- Single-mode identities plus the raw triangle inequality in the
mean-square norm. Each `b i` is the norm, not the squared norm. -/
def ModeData (x a Z : R) : Prop :=
  ∃ (I : Type) (L : List I) (l h t b : I → R),
    (L.length : R)*x = 1 ∧ total L l = 1-a ∧
    (∀ i ∈ L, Mode (l i) (h i) (t i) (b i)) ∧ Z ≤ (x*total L b)^2

/-- Combining the individual identities before separating Fourier signs
still yields `Z ≤ 0.52`. This is a second, coarser sufficient path. -/
theorem mode_head_bound {x a s m Z : R} (hx : 0 < x) (h32 : 32*x ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 < s) (hs2 : s^2 = a)
    (hm0 : 0 ≤ m) (hm : 2*a*s*m^2 = 1+a)
    (hmx : 25*m*x ≤ 13) (H : ModeData x a Z) : 25*Z ≤ 13 := by
  obtain ⟨I,L,l,h,t,b,hn,hsum,hmode,hZ⟩ := H
  have hx0 : 0 ≤ x := by grind
  by_cases big : ∃ i ∈ L, 2 < 3*l i
  · obtain ⟨i,hi,hi2⟩ := big
    obtain ⟨A,B,hAB⟩ := List.append_of_mem hi
    have H' (j) (hj : j ∈ A++B) : Mode (l j) (h j) (t j) (b j) := by
      apply hmode
      rw [hAB]
      simp only [List.mem_append,List.mem_cons] at hj ⊢
      grind
    have hln (j) (hj : j ∈ A++B) : 0 ≤ l j := (H' j hj).1
    have hbn (j) (hj : j ∈ A++B) : 0 ≤ b j := (H' j hj).2.2.2.2.2.1
    have hsl : total (A++B) l + l i = 1-a := by
      rw [hAB,append_total,total_cons] at hsum
      rw [append_total]
      grind
    have hsb : total L b = total (A++B) b + b i := by
      rw [hAB,append_total,total_cons,append_total]
      grind
    have hlen : ((A++B).length : R)*x ≤ 1 := by
      rw [hAB,List.length_append,List.length_cons,Semiring.natCast_add,Semiring.natCast_succ] at hn
      rw [List.length_append,Semiring.natCast_add]
      grind
    have hnn := total_nn _ hln
    have hbb := total_nn _ hbn
    have hrest := mode_sum (L := A++B) (l := l) (b := b) (B := 92)
      hx hlen (show 0 ≤ (25:R) by grind) (by
        intro j hj
        have := each_le_total _ hln hj
        exact mode_tiny (H' j hj) (by grind))
    have hw : 5*(x*total (A++B) b) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show 3*total (A++B) l ≤ 1 by grind) hx0
      apply of_sq (by grind)
      grind
    have hv : 25*(x*b i) ≤ 13 := by
      rcases mode_exceptional ha ha1 hs hs2 hm0 hm (hmode i hi) (by grind) with hv | hv
      · have := mul_le_mul_of_nonneg_left hv hx0
        grind
      · have := mul_le_mul_of_nonneg_left hv hx0
        grind
    have hb0 := total_nn L (f := b) (fun j hj => (hmode j hj).2.2.2.2.2.1)
    have hpos := mul_nonneg hx0 hb0
    have := congrArg (fun z => x*z) hsb
    have := to_sq (show 0 ≤ 25*(x*total L b) by grind) (show 25*(x*total L b) ≤ 18 by grind)
    grind
  · have hsmall (i) (hi : i ∈ L) : 1*(b i)^2 ≤ 12*l i := by
      have hl : 3*l i ≤ 2 := by
        apply Classical.byContradiction
        intro hn'
        exact big ⟨i,hi,by grind⟩
      have := mode_small (hmode i hi) hl
      grind
    have he := mode_sum hx (show (L.length : R)*x ≤ 1 by grind)
      (show 0 ≤ (1:R) by grind) hsmall
    rw [hsum] at he
    have := mul_pos hx ha
    grind

end PPT.Analytic

import PPT.Analytic.Pressure
import PPT.Inertia

/-!
# Scalar coefficient, block and sign counts for the resolvent

The inputs are the real and imaginary parts of the proposed angular
coefficient. The cleared equations alone do not specify the coefficient
at an opposite-sign resonance; its vanishing there is a separate input.
No analytic partial-fraction evaluation or existence of a square root
in a general ordered field is asserted.
-/

namespace PPT.Bridge.ResolventCount

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I : Type v}

def sign (e : Bool) : R := if e then 1 else -1

/-- If `λ_j=x_j+i*y_j`, then `a i j+i*b i j` is the averaged exchange
coefficient. The product with `bar λ_i+λ_j` is the sum of the signs.
The resonant locus is kept explicit. -/
structure CoefficientData (e : I → Bool) (x y : I → R) (a b : I → I → R) : Prop where
  halfplanes : ∀ i, if e i then 0 < x i else x i < 0
  re : ∀ i j, (x i+x j)*a i j-(y j-y i)*b i j = sign (e i)+sign (e j)
  im : ∀ i j, (x i+x j)*b i j+(y j-y i)*a i j = 0
  resonance : ∀ i j, x i+x j = 0 → y j-y i = 0 → a i j = 0 ∧ b i j = 0

private theorem positive_denominator {u v : R} (h : u ≠ 0 ∨ v ≠ 0) : 0 < u^2+v^2 := by
  have sqp (w : R) (hnz : w ≠ 0) : 0 < w^2 := by
    by_cases hw : 0 ≤ w
    · have hpos : 0 < w := by grind
      have := mul_pos hpos hpos
      grind
    · have hpos : 0 < -w := by grind
      have := mul_pos hpos hpos
      grind
  have h₁ := sq_nonneg (a := u)
  have h₂ := sq_nonneg (a := v)
  rcases h with hu | hv
  · have := sqp u hu
    grind
  · have := sqp v hv
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem coeff_equations {u v a b q : R}
    (hre : u*a-v*b = q) (him : u*b+v*a = 0) :
    (u^2+v^2)*a = u*q ∧ (u^2+v^2)*b = -v*q := by
  have ha := congrArg (fun z => u*z) hre
  have hb := congrArg (fun z => v*z) him
  have hc := congrArg (fun z => v*z) hre
  have hd := congrArg (fun z => u*z) him
  grind

theorem same_sign_positive {e : I → Bool} {x y : I → R} {a b : I → I → R}
    (h : CoefficientData e x y a b) {i j : I} (he : e i = e j) : 0 < a i j := by
  have hre := (coeff_equations (h.re i j) (h.im i j)).1
  have hx := h.halfplanes i
  have hx' := h.halfplanes j
  rw [← he] at hre hx'
  cases hs : e i
  · simp only [hs, Bool.false_eq_true, ite_false, sign] at hre hx hx'
    have hpos : 0 < -(x i+x j) := by grind
    have hmul := mul_pos hpos (show (0:R) < 2 by grind)
    have hden := positive_denominator (v := y j-y i) (Or.inl (show x i+x j ≠ 0 by grind))
    by_cases hn : 0 < a i j
    · exact hn
    have hnp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (x i+x j)^2+(y j-y i)^2 by grind)
      (show a i j ≤ 0 by grind)
    grind
  · simp only [hs, ite_true, sign] at hre hx hx'
    have hpos : 0 < x i+x j := by grind
    have hmul := mul_pos hpos (show (0:R) < 2 by grind)
    have hden := positive_denominator (v := y j-y i) (Or.inl (show x i+x j ≠ 0 by grind))
    by_cases hn : 0 < a i j
    · exact hn
    have hnp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (x i+x j)^2+(y j-y i)^2 by grind)
      (show a i j ≤ 0 by grind)
    grind

private theorem mul_eq_zero_of_pos {u v : R} (hu : 0 < u) (h : u*v = 0) : v = 0 := by
  by_cases hv : 0 < v
  · have := mul_pos hu hv
    grind
  by_cases hn : 0 < -v
  · have := mul_pos hu hn
    grind
  grind

theorem opposite_sign_zero {e : I → Bool} {x y : I → R} {a b : I → I → R}
    (h : CoefficientData e x y a b) {i j : I} (he : e i ≠ e j) :
    a i j = 0 ∧ b i j = 0 := by
  have hsum : (sign (e i) : R)+sign (e j) = 0 := by
    cases hi : e i <;> cases hj : e j <;> simp [hi,hj] at he ⊢ <;> simp [sign] <;> grind
  obtain ⟨hre,him⟩ := coeff_equations (h.re i j) (h.im i j)
  rw [hsum] at hre him
  by_cases hh : x i+x j = 0 ∧ y j-y i = 0
  · exact h.resonance i j hh.1 hh.2
  · have hpos := positive_denominator (u := x i+x j) (v := y j-y i) (by grind)
    exact ⟨mul_eq_zero_of_pos hpos (by grind), mul_eq_zero_of_pos hpos (by grind)⟩

theorem swapped_coefficient {e : I → Bool} {x y : I → R} {a b : I → I → R}
    (h : CoefficientData e x y a b) (i j : I) :
    a j i = a i j ∧ b j i = -(b i j) := by
  by_cases he : e i = e j
  · have hx := h.halfplanes i
    have hx' := h.halfplanes j
    rw [← he] at hx'
    have hp : x i+x j ≠ 0 := by cases hs : e i <;> simp [hs] at hx hx' <;> grind
    have hpos := positive_denominator (v := y j-y i) (Or.inl hp)
    obtain ⟨ha,hb⟩ := coeff_equations (h.re i j) (h.im i j)
    obtain ⟨ha',hb'⟩ := coeff_equations (h.re j i) (h.im j i)
    have hRe : ((x i+x j)^2+(y j-y i)^2)*(a j i-a i j) = 0 := by grind
    have hIm : ((x i+x j)^2+(y j-y i)^2)*(b j i+b i j) = 0 := by grind
    have := mul_eq_zero_of_pos hpos hRe
    have := mul_eq_zero_of_pos hpos hIm
    grind
  · obtain ⟨h₁,h₂⟩ := opposite_sign_zero h he
    obtain ⟨h₃,h₄⟩ := opposite_sign_zero h (Ne.symm he)
    grind

theorem diagonal_coefficient {e : I → Bool} {x y : I → R} {a b : I → I → R}
    (h : CoefficientData e x y a b) (i : I) :
    0 < a i i ∧ b i i = 0 := by
  exact ⟨same_sign_positive h rfl, by have := (swapped_coefficient h i i).2; grind⟩

section PairCounting

variable {n : Nat}

def plusCount (e : Fin n → Bool) : Nat := ((List.finRange n).filter e).length

def minusCount (e : Fin n → Bool) : Nat := ((List.finRange n).filter fun i => !(e i)).length

/-- The nonzero off-diagonal blocks, one entry per unordered pair. -/
def samePairs (e : Fin n → Bool) : List (Fin n × Fin n) :=
  (PPT.Inertia.pairs n).filter (fun i => e i.1 == e i.2)

private theorem pairs_succ {n : Nat} (e : Fin (n+1) → Bool) :
    (samePairs e).length =
      (if e 0 then plusCount (fun i => e i.succ)
        else minusCount (fun i => e i.succ)) + (samePairs (fun i => e i.succ)).length := by
  unfold samePairs plusCount minusCount
  rw [PPT.Inertia.pairs,List.filter_append,List.filter_map,List.filter_map]
  simp only [List.length_append,List.length_map,Function.comp_def]
  cases h : e 0
  · simp
  · simp

private theorem counts_succ {n : Nat} (e : Fin (n+1) → Bool) :
    plusCount e = plusCount (fun i => e i.succ) + (if e 0 then 1 else 0) ∧
    minusCount e = minusCount (fun i => e i.succ) + (if e 0 then 0 else 1) := by
  unfold plusCount minusCount
  simp only [List.finRange_succ,List.filter_cons,List.filter_map,Function.comp_def]
  cases h : e 0 <;> simp [List.length_map]

theorem same_pair_count (e : Fin n → Bool) :
    plusCount e + minusCount e = n ∧
    2*(samePairs e).length+n = plusCount e*plusCount e+minusCount e*minusCount e := by
  induction n with
  | zero => simp [plusCount,minusCount,samePairs,PPT.Inertia.pairs]
  | succ n ih =>
    let f : Fin n → Bool := fun i => e i.succ
    obtain ⟨hl,hr⟩ := ih f
    obtain ⟨hp,hm⟩ := counts_succ e
    have hk := pairs_succ e
    change plusCount e = plusCount f + (if e 0 then 1 else 0) at hp
    change minusCount e = minusCount f + (if e 0 then 0 else 1) at hm
    change (samePairs e).length =
      (if e 0 then plusCount f else minusCount f) + (samePairs f).length at hk
    have exp (z : Nat) : (z+1)*(z+1) = z*z+2*z+1 := by grind
    cases hs : e 0 <;>
      simp only [hs,Bool.false_eq_true,ite_true,ite_false,Nat.add_zero] at hp hm hk <;>
      rw [hp,hm,hk,exp] <;> omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The exact unnormalized count is `n + samePairs.length`.
This identity is the denominator-cleared form of `4k = n²+v²+2n`. -/
theorem normalized_pair_count (e : Fin n → Bool) {x : R} (hx : (n : R)*x = 1) :
    4*((n + (samePairs e).length : Nat) : R)*x^2 =
      1+((plusCount e : R)-(minusCount e : R))^2*x^2+2*x := by
  obtain ⟨hl,hr⟩ := same_pair_count e
  have ha := congrArg (fun z : Nat => (z : R)) hl
  have hb := congrArg (fun z : Nat => (z : R)) hr
  simp only [Semiring.natCast_add,Semiring.natCast_mul] at ha hb ⊢
  have := congrArg (fun z : R => z*x^2) hb
  have hg : ((plusCount e : R)+(minusCount e : R))*x = 1 := by grind
  have := congrArg (fun z : R => z^2) hg
  have := congrArg (fun z : R => z*x) hx
  grind

end PairCounting

section Padding

open PPT.Analytic

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_append_zero_pad (L : List R) (k : Nat) (f : R → R) (hf : f 0 = 0) :
    PPT.Analytic.total (L ++ List.replicate k (0:R)) f = PPT.Analytic.total L f := by
  induction L with
  | nil =>
    simp only [List.nil_append,total_nil]
    induction k with
    | zero => exact total_nil _
    | succ k ih =>
      rw [List.replicate_succ,total_cons,hf,ih,Semiring.add_zero]
  | cons i L ih => simp only [List.cons_append,total_cons,ih]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- It is only an upper bound on the positive eigenvalue count of the
possibly singular sandwiched operator. Zero padding yields the exact
length required by the frozen scalar `Spectrum` interface and changes
neither its first nor its second spectral moment. -/
theorem spectrum_of_count_le {x β j T H P U u v : R} (L : List R) (k : Nat)
    (hlen : L.length ≤ k) (hcount : 4*(k : R)*x^2 = 1+j+2*x)
    (htr : P ≤ x^2 * PPT.Analytic.total L id) (hhs : x^2 * PPT.Analytic.total L (fun t => t^2) ≤ U)
    (hs : u+v = 1+T) (hv : v ≤ u) (hp : P = u+(1-β)*v+H) :
    Spectrum x β j T H P U := by
  let L' := L ++ List.replicate (k-L.length) (0:R)
  have he : L'.length = k := by simp [L']; omega
  refine ⟨L',u,v,by simpa only [he] using hcount,?_,?_,hs,hv,hp⟩
  · rwa [total_append_zero_pad _ _ _ rfl]
  · rwa [total_append_zero_pad _ _ _ (by grind)]

end Padding

end PPT.Bridge.ResolventCount


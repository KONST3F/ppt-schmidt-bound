import PPT.Analytic.DefectPolynomials

/-!
# The scalar limit interface for the paired logarithm comparison

The only analytic identity in this file is supplied as `LogSeries`:
the ordinary log expansion through its linear term on |z|<1. The
ordered convergence relation is also explicit. The pointwise
concentration of the even and odd log profiles is a conclusion.
-/

namespace PPT.Analytic.DefectConcentration
open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def logTail (N : Nat) (z : R) :=
  PPT.Analytic.total (List.range N) (fun n => z^(n+2)/((n:R)+2))

def plusArg (p w t : R) := p*t^2+t*w
def minusArg (p w t : R) := p*t^2-t*w

theorem finite_split (N : Nat) (p w t : R) :
    2*t^2*truncatedEven N p w t = logTail N (plusArg p w t)+logTail N (minusArg p w t) ∧
    2*t^2*truncatedOdd N p w t = logTail N (plusArg p w t)-logTail N (minusArg p w t) := by
  unfold truncatedEven truncatedOdd logTail
  simp only [← total_scale,← total_add,← total_sub]
  have h (n : Nat) :
      2*t^2*evenTerm p w t n = plusArg p w t ^ (n+2)/((n:R)+2)+minusArg p w t ^ (n+2)/((n:R)+2) ∧
      2*t^2*oddTerm p w t n = plusArg p w t ^ (n+2)/((n:R)+2)-minusArg p w t ^ (n+2)/((n:R)+2) := by
    have hn := natCast_nonneg (R:=R) (a:=n)
    have hpos : 0 < (n:R)+2 := by grind
    have hneq : (n:R)+2 ≠ 0 := by grind
    have hp := Field.mul_inv_cancel hneq
    obtain ⟨hl,hr⟩ := term_sum_difference p w t n hneq
    change 2*t^2*((n:R)+2)*evenTerm p w t n =
        plusArg p w t ^ (n+2)+minusArg p w t ^ (n+2) at hl
    change 2*t^2*((n:R)+2)*oddTerm p w t n =
        plusArg p w t ^ (n+2)-minusArg p w t ^ (n+2) at hr
    constructor
    · have hEl := congrArg (fun x => x*((n:R)+2)⁻¹) hl
      simp only [Field.div_eq_mul_inv]
      grind
    · have hOr := congrArg (fun x => x*((n:R)+2)⁻¹) hr
      simp only [Field.div_eq_mul_inv]
      grind
  exact ⟨congrArg (PPT.Analytic.total _) (funext fun n => (h n).1),
    congrArg (PPT.Analytic.total _) (funext fun n => (h n).2)⟩

/-- Order-preserving convergence of scalar sequences. We don't assert
that arbitrary sequences converge. -/
structure OrderedLimit (R : Type u) [Field R] [LE R] where
  tends : (Nat → R) → R → Prop
  constant : ∀ a, tends (fun _ => a) a
  add : ∀ {s t a b}, tends s a → tends t b → tends (fun n => s n + t n) (a+b)
  scale : ∀ c {s a}, tends s a → tends (fun n => c*s n) (c*a)
  le : ∀ {s t a b}, tends s a → tends t b → (∀ n, s n ≤ t n) → a ≤ b

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem OrderedLimit.sub (L : OrderedLimit R) {s t : Nat → R} {a b : R}
    (hs : L.tends s a) (ht : L.tends t b) : L.tends (fun n => s n-t n) (a-b) := by
  have hh := L.add hs (L.scale (-1) ht)
  have he : (fun n => s n + (-1)*t n) = fun n => s n - t n := by
    funext n; grind
  rwa [he,show a+(-1)*b = a-b by grind] at hh

def LogSeries (L : OrderedLimit R) (log : R → R) : Prop :=
  ∀ z, -1 < z → z < 1 → L.tends (fun N => logTail N z) (-log (1-z)-z)

def even (log : R → R) (p w t : R) :=
  ((-log (1-plusArg p w t)-plusArg p w t) + (-log (1-minusArg p w t)-minusArg p w t))/(2*t^2)

def odd (log : R → R) (p w t : R) :=
  ((-log (1-plusArg p w t)-plusArg p w t) - (-log (1-minusArg p w t)-minusArg p w t))/(2*t^2)

/-- Passing the exact paired polynomial formulas to their supplied
limits identifies the two normalized log profiles. -/
theorem tails_tend (L : OrderedLimit R) (log : R → R) (hlog : LogSeries L log)
    {p w t : R} (ht : 0 < t)
    (hu₁ : -1 < plusArg p w t) (hu₂ : plusArg p w t < 1)
    (hv₁ : -1 < minusArg p w t) (hv₂ : minusArg p w t < 1) :
    L.tends (fun N => truncatedEven N p w t) (even log p w t) ∧
    L.tends (fun N => truncatedOdd N p w t) (odd log p w t) := by
  let d := 2*t^2
  have hdpos : 0 < d := by
    have hx := mul_pos ht ht
    have := mul_pos (show (0:R)<2 by grind) hx
    dsimp only [d]
    grind
  have hd : d ≠ 0 := by grind
  have e := hlog _ hu₁ hu₂
  have o := hlog _ hv₁ hv₂
  have ha := L.scale d⁻¹ (L.add e o)
  have hb := L.scale d⁻¹ (L.sub e o)
  have he : (fun N => d⁻¹*(logTail N (plusArg p w t)+logTail N (minusArg p w t))) =
      fun N => truncatedEven N p w t := by
    funext N
    rw [← (finite_split N p w t).1]
    change d⁻¹*(d*truncatedEven N p w t)=_
    rw [← Semiring.mul_assoc,Field.inv_mul_cancel hd,Semiring.one_mul]
  have ho : (fun N => d⁻¹*(logTail N (plusArg p w t)-logTail N (minusArg p w t))) =
      fun N => truncatedOdd N p w t := by
    funext N
    rw [← (finite_split N p w t).2]
    change d⁻¹*(d*truncatedOdd N p w t)=_
    rw [← Semiring.mul_assoc,Field.inv_mul_cancel hd,Semiring.one_mul]
  rw [he] at ha
  rw [ho] at hb
  exact ⟨by simpa only [even,Field.div_eq_mul_inv,CommRing.mul_comm,d] using ha,
         by simpa only [odd,Field.div_eq_mul_inv,CommRing.mul_comm,d] using hb⟩

theorem even_odd_mono (L : OrderedLimit R) (log : R → R) (hlog : LogSeries L log)
    {p w t T : R} (hp : 0 ≤ p) (hw : 0 ≤ w) (ht : 0 < t) (hT : t ≤ T)
    (hua : -1 < plusArg p w t) (hub : plusArg p w t < 1)
    (hva : -1 < minusArg p w t) (hvb : minusArg p w t < 1)
    (hUa : -1 < plusArg p w T) (hUb : plusArg p w T < 1)
    (hVa : -1 < minusArg p w T) (hVb : minusArg p w T < 1) :
    even log p w t ≤ even log p w T ∧ odd log p w t ≤ odd log p w T := by
  obtain ⟨he,ho⟩ := tails_tend L log hlog ht hua hub hva hvb
  obtain ⟨he',ho'⟩ := tails_tend L log hlog (show 0<T by grind) hUa hUb hVa hVb
  exact ⟨L.le he he' (fun N => (truncated_mono N hp hw (show 0 ≤ t by grind) hT).1),
         L.le ho ho' (fun N => (truncated_mono N hp hw (show 0 ≤ t by grind) hT).2)⟩

/-- The normalized positive and negative logarithms are exactly
p+even±odd, including the cancellation of the linear angular term. -/
theorem normalized_pair (log : R → R) {p w t : R} (ht : 0 < t) :
    t^2*(p+even log p w t+odd log p w t) = -t*w-log (1-plusArg p w t) ∧
    t^2*(p+even log p w t-odd log p w t) = t*w-log (1-minusArg p w t) := by
  have hdpos := mul_pos (show (0:R)<2 by grind) (mul_pos ht ht)
  have hd : 2*t^2 ≠ 0 := by grind
  have h := Field.mul_inv_cancel hd
  unfold even odd plusArg minusArg
  generalize he : log (1-(p*t^2+t*w))=u
  generalize ho : log (1-(p*t^2-t*w))=v
  simp only [Field.div_eq_mul_inv]
  grind

/-- It is sufficient to check positivity of the plus denominator at
the enlarged radius. Both arguments lie in (-1,1) at both radii. -/
theorem argument_interval {p w t T : R} (hp : 0 ≤ p) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hT : t ≤ T) (hlarge : plusArg p w T < 1) :
    -1 < plusArg p w t ∧ plusArg p w t < 1 ∧
    -1 < minusArg p w t ∧ minusArg p w t < 1 := by
  have h₁ := mul_le_mul_of_nonneg_left (PPT.Analytic.to_sq ht hT) hp
  have h₂ := mul_le_mul_of_nonneg_right hT hw
  have h₃ := mul_nonneg hp (sq_nonneg (a:=t))
  have h₄ := mul_nonneg ht hw
  unfold plusArg minusArg at *
  grind

theorem odd_nn (L : OrderedLimit R) (log : R → R) (hlog : LogSeries L log)
    {p w t : R} (hp : 0 ≤ p) (hw : 0 ≤ w) (ht : 0 < t)
    (hu₁ : -1 < plusArg p w t) (hu₂ : plusArg p w t < 1)
    (hv₁ : -1 < minusArg p w t) (hv₂ : minusArg p w t < 1) : 0 ≤ odd log p w t := by
  apply L.le (L.constant 0) (tails_tend L log hlog ht hu₁ hu₂ hv₁ hv₂).2
  intro N
  apply total_nn
  have hpow (j : Nat) : 0 ≤ t^j := by
    induction j
    · simp [Semiring.pow_zero]; grind
    · simp only [Semiring.pow_succ]
      exact mul_nonneg (by assumption) (by grind)
  intro j hj
  unfold oddTerm
  have hp0 : 0 < (j:R)+2 := by have := natCast_nonneg (R:=R) (a:=j); grind
  have hid := Field.mul_inv_cancel (show (j:R)+2≠0 by grind)
  have hi : 0 ≤ ((j:R)+2)⁻¹ := by apply cancel_pos hp0; grind
  rw [Field.div_eq_mul_inv]
  exact mul_nonneg (mul_nonneg (hpow j) hi) (split_nn (mul_nonneg hp (by grind)) hw _).2

end
end PPT.Analytic.DefectConcentration


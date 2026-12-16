import PPT.Finite.Circle

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Cauchy's first coefficient for algebraic rational expressions

A rational expression formed from factors 1+a*w with |a|<1 has
no negative harmonics. Its linear coefficient is therefore read out by
the conjugate wave; the proof uses the bounded backward recurrence of
the mean rather than an infinite expansion.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}
variable (A : Angles E) (L : Readout K R) (hR : Arch R)

theorem circle_linear_ne {a : K} (ha : L.re (sq a)<1) (t : Θ) :
    1+a*circle A t ≠ 0 := by
  intro hc
  have he : a*circle A t= -1 := by grind
  have hh := congrArg (fun z => L.re (sq z)) he
  rw [L.sq_product,circle_unit,L.one,Semiring.mul_one] at hh
  have h1 : sq (-1:K)=1 := by unfold sq; rw [bar_neg,Hermitian.bar_one]; grind
  rw [h1,L.one] at hh
  grind

theorem circle_silent_add {f g : Θ → K}
    (hf : Silent E (circle A) f) (hg : Silent E (circle A) g) :
    Silent E (circle A) (fun t => f t+g t) := by
  intro k
  have he (t : Θ) : circle A t^k*(f t+g t) = circle A t^k*f t+circle A t^k*g t := by grind
  simp only [he,E.add,hf k,hg k,AddCommMonoid.zero_add]

include hR in
theorem circle_silent_inv {f : Θ → K} (hf : A.regular f) (hs : Silent E (circle A) f)
    {a : K} (ha : L.re (sq a)<1) :
    Silent E (circle A) (fun t => (1+a*circle A t)⁻¹*f t) := by
  have hu := circle_regular A
  have hq : A.regular (fun t => 1+a*circle A t) :=
    A.add (A.regular_const _) (A.mul (A.regular_const _) hu)
  have he := circle_linear_ne A L ha
  have hv := A.mul (A.inv hq he) hf
  apply (A.toTestMean.resolve L hR) hu (circle_unit A) hv a ha
  have hh : (fun t => (1+a*circle A t)*((1+a*circle A t)⁻¹*f t)) = f := by
    funext t
    rw [← Semiring.mul_assoc,Field.mul_inv_cancel (he t),Semiring.one_mul]
  rwa [hh]

theorem circle_silent_zero : Silent E (circle A) (fun _ => 0) := by
  intro k
  simp only [Semiring.mul_zero]
  have h := E.scale (0:K) (fun t => (1:K))
  simpa only [Semiring.zero_mul] using h

/-- Rational denominator factors must be bounded uniformly away from zero
on the unit disk; each validity test uses a strict squared-modulus bound. -/
inductive CircleRat (K : Type) where
  | constant : K → CircleRat K
  | var : CircleRat K
  | add : CircleRat K → CircleRat K → CircleRat K
  | mul : CircleRat K → CircleRat K → CircleRat K
  | linInv : K → CircleRat K

namespace CircleRat
omit [Hermitian K] in
def val (z : K) : CircleRat K → K
  | constant b => b
  | var => z
  | add f g => val z f+val z g
  | mul f g => val z f*val z g
  | linInv a => (1+a*z)⁻¹

omit [Hermitian K] in
def deriv : CircleRat K → K
  | constant _ => 0
  | var => 1
  | add f g => deriv f+deriv g
  | mul f g => val 0 f*deriv g+deriv f*val 0 g
  | linInv a => -a

def Good : CircleRat K → Prop
  | constant _ | var => True
  | add f g | mul f g => Good f ∧ Good g
  | linInv a => L.re (sq a) < 1

omit [Hermitian K] in
def rem (f : CircleRat K) : CircleRat K :=
  match f with
  | constant _ | var => constant 0
  | add g h => add (rem g) (rem h)
  | mul g h => add (add (mul (constant (val 0 g)) (rem h)) (mul (constant (val 0 h)) (rem g)))
      (mul (add (constant (deriv g)) (mul var (rem g))) (add (constant (deriv h)) (mul var (rem h))))
  | linInv a => mul (constant (a*a)) (linInv a)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem rem_good (f : CircleRat K) (hf : Good L f) : Good L (rem f) := by
  induction f with
  | constant _ | var => trivial
  | add f g ihf ihg => exact ⟨ihf hf.1,ihg hf.2⟩
  | mul f g ihf ihg =>
    exact ⟨⟨⟨trivial,ihg hf.2⟩,⟨trivial,ihf hf.1⟩⟩,⟨⟨trivial,trivial,ihf hf.1⟩,⟨trivial,trivial,ihg hf.2⟩⟩⟩
  | linInv a => exact ⟨trivial,hf⟩

theorem regular_val (f : CircleRat K) (hf : Good L f) :
    A.regular (fun t => val (circle A t) f) := by
  induction f with
  | constant b => exact A.regular_const _
  | var => exact circle_regular A
  | add f g ihf ihg => exact A.add (ihf hf.1) (ihg hf.2)
  | mul f g ihf ihg => exact A.mul (ihf hf.1) (ihg hf.2)
  | linInv a => exact A.inv (A.add (A.regular_const _)
      (A.mul (A.regular_const _) (circle_regular A))) (circle_linear_ne A L hf)

theorem jet (f : CircleRat K) (hf : Good L f) (t : Θ) :
    val (circle A t) f = val 0 f + circle A t*deriv f + circle A t^2*val (circle A t) (rem f) := by
  induction f with
  | constant _ | var => simp only [val,deriv,rem,Semiring.mul_zero,Semiring.mul_one]; grind
  | add f g ihf ihg =>
    simp only [val,deriv,rem,ihf hf.1,ihg hf.2]
    grind
  | mul f g ihf ihg =>
    simp only [val,deriv,rem,ihf hf.1,ihg hf.2]
    grind
  | linInv a =>
    let w := circle A t
    have ha := Field.mul_inv_cancel (circle_linear_ne A L hf t)
    simp only [val,deriv,rem,Semiring.mul_zero,AddCommMonoid.add_zero,Field.inv_one]
    change (1+a*w) * (1+a*w)⁻¹ = 1 at ha
    change (1+a*w)⁻¹ = 1+w*(-a)+w^2*(a*a*(1+a*w)⁻¹)
    have h' := congrArg (fun y => (1-a*w)*y) ha
    grind

include hR in
theorem silent_mul (f : CircleRat K) (hf : Good L f) {g : Θ → K}
    (hg : A.regular g) (hs : Silent E (circle A) g) :
    Silent E (circle A) (fun t => val (circle A t) f*g t) := by
  induction f generalizing g with
  | constant b => exact hs.scale _
  | var => exact hs.next
  | add f q ihf ihq =>
    have he (t : Θ) : val (circle A t) (f.add q)*g t =
        val (circle A t) f*g t+val (circle A t) q*g t := by simp only [val]; grind
    simp only [he]
    exact circle_silent_add A (ihf hf.1 hg hs) (ihq hf.2 hg hs)
  | mul f q ihf ihq =>
    simp only [val,Semiring.mul_assoc]
    exact ihf hf.1 (A.mul (regular_val A L q hf.2) hg) (ihq hf.2 hg hs)
  | linInv a => exact circle_silent_inv A L hR hg hs hf

include hR in
theorem constant_mean (f : CircleRat K) (hf : Good L f) :
    E.eval (fun t => val (circle A t) f) = val 0 f := by
  simp only [jet A L f hf,E.add,avg_const E A.unital]
  have he (t : Θ) : circle A t*deriv f = deriv f*circle A t := by grind
  have hv := (A.silent_w true).mean
  change E.eval (circle A)=0 at hv
  simp only [he,E.scale,hv,Semiring.mul_zero,AddCommMonoid.add_zero]
  have hh : (fun t => circle A t^2*val (circle A t) f.rem) =
      fun t => val (circle A t) f.rem*(circle A t*circle A t) := by
    funext t
    grind
  rw [hh,(silent_mul A L hR f.rem (rem_good L f hf)
    (A.mul (circle_regular A) (circle_regular A)) (A.silent_w true).next).mean,AddCommMonoid.add_zero]

include hR in
theorem derivative_mean (f : CircleRat K) (hf : Good L f) :
    coefficientAt A (fun t => val (circle A t) f) 1 = deriv f := by
  have he (t : Θ) : bar (circle A t)^1 * val (circle A t) f =
      val 0 f*bar (circle A t) + deriv f + val (circle A t) f.rem*circle A t := by
    rw [jet A L f hf]
    have hu := circle_unit A t
    unfold sq at hu
    grind
  unfold coefficientAt
  simp only [he,E.add,E.scale,avg_const E A.unital]
  have h1 : E.eval (fun t => bar (circle A t))=0 := by
    have hh := circle_negative A 0
    change E.eval (fun t => bar (circle A t)^1)=0 at hh
    simpa only [Semiring.pow_one] using hh
  rw [h1,Semiring.mul_zero,AddCommMonoid.zero_add,
    (silent_mul A L hR f.rem (rem_good L f hf) (circle_regular A) (A.silent_w true)).mean,
    AddCommMonoid.add_zero]

end CircleRat
end Phase

end
end PPT.Finite

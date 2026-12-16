import PPT.Foundation

/-!
# A nonnegative form on the rank-at-most-two locus

This is the low-rank implication in Appendix A, over any field with
the involution and cone used for Gram matrices. In place of projecting
a kernel, we expand an alternating identity involving the first two
columns of a rank-two factorization. It gives the same recurrence.
The determinant on rows and columns 0, 2, 3 then gives the two possible
values of the coefficient at index five. Each yields a sum of squares.

No complex-number implementation, spectral theorem, or ensemble
decomposition theorem is used here.
-/

namespace PPT.Example
open Lean.Grind
variable {K : Type} [Field K]

/-- Matrix X(h), using only coefficients with indices 0 through 6. -/
def perturbed (h : Nat → K) (e : K) (p : Fin 4 × Fin 4) :=
  h (p.1.val + p.2.val) + if p.1=2 ∧ p.2=3 then e*h 1 else if p.1=3 ∧ p.2=2 then -(e*h 1) else 0

private def bil (u v p q : Fin 4 → K) (i j : Fin 4) := u i * p j + v i * q j

/-- If only the last off-diagonal pair is asymmetric, the first two
columns in the right-hand factor are linearly dependent. -/
private theorem skew_minor (u v p q : Fin 4 → K)
    (s01 : bil u v p q 0 1 = bil u v p q 1 0)
    (s02 : bil u v p q 0 2 = bil u v p q 2 0)
    (s03 : bil u v p q 0 3 = bil u v p q 3 0)
    (s12 : bil u v p q 1 2 = bil u v p q 2 1)
    (s13 : bil u v p q 1 3 = bil u v p q 3 1)
    (sk : bil u v p q 2 3 ≠ bil u v p q 3 2) :
    p 0*q 1 - p 1*q 0 = 0 := by
  have eq :
      (p 0*q 1 - p 1*q 0)*(bil u v p q 2 3-bil u v p q 3 2) =
      (p 2*q 3 - p 3*q 2)*(bil u v p q 1 0-bil u v p q 0 1)
      + (bil u v p q 2 0 - bil u v p q 0 2)*(p 3*q 1-p 1*q 3)
      + (bil u v p q 2 1 - bil u v p q 1 2)*(p 0*q 3-p 3*q 0)
      - (bil u v p q 3 0 - bil u v p q 0 3)*(p 2*q 1-p 1*q 2)
      - (bil u v p q 3 1 - bil u v p q 1 3)*(p 0*q 2-p 2*q 0) := by
    unfold bil
    grind
  rw [s01,s02,s03,s12,s13] at eq
  grind

private theorem det_zero (u v p q : Fin 4 → K) :
    bil u v p q 0 0*(bil u v p q 2 2*bil u v p q 3 3 - bil u v p q 2 3*bil u v p q 3 2) -
    bil u v p q 0 2*(bil u v p q 2 0*bil u v p q 3 3 - bil u v p q 2 3*bil u v p q 3 0) +
    bil u v p q 0 3*(bil u v p q 2 0*bil u v p q 3 2 - bil u v p q 2 2*bil u v p q 3 0) = 0 := by
  unfold bil
  grind


private theorem first_two (u v p q : Fin 4 → K) (hp : p 0*q 1 - p 1*q 0 = 0)
    (i : Fin 4) :
    bil u v p q 0 0 * bil u v p q i 1 = bil u v p q 0 1 * bil u v p q i 0 := by
  have he := congrArg (fun z => (u 0 * v i - u i * v 0)*z) hp
  unfold bil
  grind

private theorem skew_nonzero (e y : K) (he : 1000 * e = 1) (hne : y ≠ 0) :
    ∀ x : K, x + e*y ≠ x + -(e*y) := by
  intro x eq
  have h : 2*e*y = 0 := by grind
  have hz := congrArg (fun t => 500*t) h
  have hw := congrArg (fun t => t*y) he
  grind

/-- The first two columns force a geometric progression. The 3-by-3
minor then factors into a product of two possible deviations. -/
private theorem shape (a b c d f g k e : K) (hab : b ≠ 0)
    (hb : a*c = b*b) (hc : a*d = b*c) (hd : a*f = b*d)
    (det : a*(f*k - (g+e*b)*(g+ -(e*b))) - c*(c*k - (g+e*b)*d) +
        d*(c*(g+ -(e*b))-f*d) = 0) :
    ∃ z, b = a*z ∧ c = a*z^2 ∧ f = a*z^4 ∧
       (g = a*z^5 + e*b ∨ g = a*z^5 - e*b) := by
  have ha : a ≠ 0 := by grind
  let z := b/a
  have b1 : b = a*z := by unfold z; grind
  have c2 : c = a*z^2 := by rw [b1] at hb; grind
  have d3 : d = a*z^3 := by rw [b1,c2] at hc; grind
  have f4 : f = a*z^4 := by rw [b1,d3] at hd; grind
  refine ⟨z,b1,c2,f4,?_⟩
  rw [c2, d3, f4] at det
  have eq : a * (g - (a*z^5+e*b)) * (g - (a*z^5-e*b)) = 0 := by grind
  grind

private theorem recurrence (h : Nat → K) (e : K) (he : 1000*e = 1)
    (hb : h 1 ≠ 0) (hr : RankLE 2 (perturbed h e)) :
    ∃ z, h 1 = h 0*z ∧ h 2 = h 0*z^2 ∧ h 4 = h 0*z^4 ∧
       (h 5 = h 0*z^5 + e*h 1 ∨ h 5 = h 0*z^5 - e*h 1) := by
  obtain ⟨a,b,ab⟩ := hr
  have fact (i j : Fin 4) : bil (a 0) (a 1) (b 0) (b 1) i j = perturbed h e (i,j) := by
    have H := ab i j
    change perturbed h e (i,j) = a 0 i * b 0 j + (a 1 i * b 1 j + 0) at H
    unfold bil
    grind
  have hd : b 0 0*b 1 1 - b 0 1*b 1 0 = 0 := by
    apply skew_minor (a 0) (a 1) (b 0) (b 1)
    all_goals rw [fact,fact]
    all_goals first | rfl | exact skew_nonzero e (h 1) he hb (h 5)
  have f1 := first_two (a 0) (a 1) (b 0) (b 1) hd 1
  have f2 := first_two (a 0) (a 1) (b 0) (b 1) hd 2
  have f3 := first_two (a 0) (a 1) (b 0) (b 1) hd 3
  have det := det_zero (a 0) (a 1) (b 0) (b 1)
  simp only [fact] at f1 f2 f3 det
  change (h 0+0)*(h 2+0) = (h 1+0)*(h 1+0) at f1
  change (h 0+0)*(h 3+0) = (h 1+0)*(h 2+0) at f2
  change (h 0+0)*(h 4+0) = (h 1+0)*(h 3+0) at f3
  change (h 0+0)*((h 4+0)*(h 6+0) - (h 5+e*h 1)*(h 5+ -(e*h 1))) -
    (h 2+0)*((h 2+0)*(h 6+0) - (h 5+e*h 1)*(h 3+0)) +
    (h 3+0)*((h 2+0)*(h 5+ -(e*h 1)) - (h 4+0)*(h 3+0)) = 0 at det
  exact shape (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) e hb
    (by grind) (by grind) (by grind) (by grind)

variable [Hermitian K]

def sq (x : K) := x * bar x

private theorem scale10 (x : K) : Hermitian.cone (100 * sq x) := by
  have b : bar (10:K) = 10 := by
    have h : (10:K) = 1+1+1+1+1+1+1+1+1+1 := by grind
    rw [h]
    simp only [Hermitian.bar_add, Hermitian.bar_one]
  have h := Hermitian.cone_norm (10 * x)
  rw [Hermitian.bar_mul,b] at h
  unfold sq
  rw [show 100 * (x * bar x) = 10 * x * (10 * bar x) by grind]
  exact h

private theorem scale50 (x : K) : Hermitian.cone (2500 * sq x) := by
  have b : bar (5:K) = 5 := by
    have h : (5:K) = 1+1+1+1+1 := by grind
    rw [h]
    simp only [Hermitian.bar_add, Hermitian.bar_one]
  have h := scale10 (5 * x)
  unfold sq at *
  rw [Hermitian.bar_mul,b] at h
  rw [show 2500 * (x * bar x) = 100 * (5 * x * (5 * bar x)) by grind]
  exact h

/-- The value of 2500 Q(h), evaluated on a = h₀, b = h₁, c = h₂,
f = h₄ and g = h₅. The coefficient -4999 uses ε = 1/1000. -/
def scaled (a b c f g : K) : K :=
  100*sq (5*a+f) + 2500*sq c - 4999*sq b - 500*(bar b*g+b*bar g)

private theorem squares (a e z : K) (he : 1000*e = 1) (be : bar e = e) :
    scaled a (a*z) (a*z^2) (a*z^4) (a*z^5 + e*(a*z)) =
      100 * sq (a*(5-5*z*bar z+z^4)) ∧
    scaled a (a*z) (a*z^2) (a*z^4) (a*z^5 - e*(a*z)) =
      100 * sq (a*(5-5*z*bar z+z^4)) + (sq (a*z) + sq (a*z)) := by
  have b : bar (5:K) = 5 := by
    have h : (5:K) = 1+1+1+1+1 := by grind
    rw [h]
    simp only [Hermitian.bar_add, Hermitian.bar_one]
  have b2 : z^2 = z*z := by grind
  have b4 : z^4 = (z*z)*(z*z) := by grind
  have b5 : z^5 = (z*z)*(z*z)*z := by grind
  have h := congrArg (fun t => t*a*z*bar a*bar z) he
  unfold scaled sq
  simp only [b2,b4,b5,Hermitian.bar_add,Hermitian.bar_mul,bar_sub,Hermitian.bar_bar,b,be]
  constructor <;> grind

/-- The witness, multiplied by 2500, belongs to the nonnegative cone
on every rank-at-most-two vector in the perturbed Hankel subspace. -/
theorem witness_nonnegative (h : Nat → K) (e : K) (he : 1000*e = 1)
    (be : bar e = e) (hr : RankLE 2 (perturbed h e)) :
    Hermitian.cone (scaled (h 0) (h 1) (h 2) (h 4) (h 5)) := by
  by_cases hb : h 1 = 0
  · have hq := Hermitian.cone_add _ _ (scale10 (5*h 0+h 4)) (scale50 (h 2))
    unfold scaled sq at *
    rw [hb,Hermitian.bar_zero]
    grind
  obtain ⟨z,b1,c2,f4,h5⟩ := recurrence h e he hb hr
  have hs := squares (h 0) e z he be
  have hc := scale10 (h 0*(5-5*z*bar z+z^4))
  rcases h5 with h5 | h5
  · rw [h5,b1,c2,f4,hs.1]
    exact hc
  · rw [h5,b1,c2,f4,hs.2]
    exact Hermitian.cone_add _ _ hc
      (Hermitian.cone_add _ _ (Hermitian.cone_norm _) (Hermitian.cone_norm _))

end PPT.Example

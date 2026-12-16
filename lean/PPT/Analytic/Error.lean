import PPT.Analytic.Parameters

/-!
# Scalar algebra of the determinant estimates

These inequalities are independent of dimension. They treat the
coefficient bound for the tail, the mixed Cauchy step, and the
pointwise error estimate used after cancellation in the trace.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- From `|2a₂−a₁²|η² ≤ 2v+u²`, `u=|a₁|η`, `v=|a₂|η²`,
continue to the first three squared coefficient norms. -/
theorem coefficient_cost {u v t : R} (ht : t ≤ 2*v+u^2) :
    t ≤ 1+u^2+v^2 := by
  have := sq_nonneg (a := 1-v)
  grind

/-- The two-term Cauchy estimate in the mixed block.
Here `a = |ℓ(U)|`, `b = |ℓ(V)|`, `r = |ℓ(U)ℓ(V)−H(U,V)|`,
`t = |H(U,V)|`, and `p=1+z`; `A,T` are the corresponding unscaled
magnitudes for the original leading matrix. -/
theorem mixed_cauchy {a b r t p w K A T : R}
    (hw : 0 ≤ w) (hp : 0 ≤ p) (ht : 0 ≤ t) (htri : t ≤ a*b+r)
    (hcoeff : w*b^2+w^2*r^2 ≤ K-1)
    (hA : A^2 = p*a^2) (hT : T^2 = p*t^2) :
    w^2*T^2 ≤ (K-1)*(p+w*A^2) := by
  have hsq := mul_le_mul_of_nonneg_left (to_sq ht htri) (sq_nonneg (a := w))
  have hcross := mul_nonneg hw (sq_nonneg (a := b-w*a*r))
  have hwa := mul_nonneg hw (sq_nonneg (a := a))
  have hlarge := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ 1+w*a^2 by grind)
  have hc : w^2*t^2 ≤ (K-1)*(1+w*a^2) := by grind
  have := mul_le_mul_of_nonneg_left hc hp
  have := congrArg (fun z => z*(K-1)*w) hA
  have := congrArg (fun z => z*w^2) hT
  grind

private theorem cubic_budget {A : R} (ha : 0 ≤ A) : 256*A^3*(1-A) ≤ 27 := by
  have hsq := sq_nonneg (a := A)
  have := mul_nonneg (sq_nonneg (a := 4*A-3)) (show 0 ≤ 16*A^2+8*A+3 by grind)
  grind

private theorem cosine_budget {A S : R}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hAS : A^2+S^2 = 1) :
    5*S*(2+A^2*(1+A)) ≤ 11 := by
  have hA2 := sq_nonneg (a := A)
  have hS2 := sq_nonneg (a := 1-S)
  have hA3 := mul_nonneg hA hA2
  have h0 := mul_le_mul_of_nonneg_right (show 2*S ≤ 2-A^2 by grind)
    (show 0 ≤ 2+A^2*(1+A) by grind)
  have h1 := mul_nonneg hA3 (show 0 ≤ 1-A by grind)
  have h2 := mul_le_mul_of_nonneg_right (show 2+A ≤ 3 by grind) h1
  have h3 := cubic_budget hA
  grind

private theorem upper_endpoint {A S y : R}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hS : 0 ≤ S) (hAS : A^2+S^2 = 1)
    (hy : 0 ≤ y) :
    10*(S*(1-2*y^2)+2*A*S*y^2+2*A*S^2*y*((1-2*y^2)+y^2)) ≤ 11 := by
  have hsq := sq_nonneg (a := 2*S*y-A*(1+A))
  have hz : 4*A*S*y ≤ 4*(1-A)*y^2 + A^2*(1+A) := by
    have := congrArg (fun z => z*y^2) hAS
    apply cancel_pos (show 0 < 1+A by grind)
    grind
  have := mul_le_mul_of_nonneg_left hz hS
  have := mul_nonneg (mul_nonneg hA (sq_nonneg (a := S))) (mul_nonneg hy (sq_nonneg (a := y)))
  have := cosine_budget hA hA1 hAS
  grind

private theorem lower_endpoint {A S y : R}
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hS1 : S ≤ 1) (hAS : A^2+S^2 = 1)
    (hy1 : y ≤ 1) :
    10*(2*A*S*y^2+2*A*S^2*y*y^2) ≤ 22*y^2 := by
  have hs := sq_nonneg (a := A-S)
  have hsy := mul_le_mul_of_nonneg_left hy1 hS
  have := mul_le_mul_of_nonneg_left (show S*y ≤ 1 by grind) (mul_nonneg hA hS)
  have := mul_le_mul_of_nonneg_right (show A*S+A*S^2*y ≤ 1 by grind) (sq_nonneg (a := y))
  have := sq_nonneg (a := y)
  grind

/-- The pointwise `1.1` inequality for nonnegative `A=|cos θ|, S=|sin θ|`,
`y=|Im λ|`, `u=1−|λ|²`. It is used *after* the common correction cancels
in the trace, not as a termwise identity for the trace error itself. -/
theorem linear_error {A S y u : R} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hAS : A^2+S^2 = 1) (hy : 0 ≤ y) (hu : 0 ≤ u) (hdefect : u+2*y^2 ≤ 1) :
    10*(S*u+2*A*S*y^2+2*A*S^2*y*(u+y^2)) ≤ 11*(u+2*y^2) := by
  have hA1 : A ≤ 1 := by
    have := sq_nonneg (a := S)
    apply of_sq (by grind)
    grind
  have hS1 : S ≤ 1 := by
    have := sq_nonneg (a := A)
    apply of_sq (by grind)
    grind
  have hy1 : y ≤ 1 := by apply of_sq (by grind); grind
  by_cases h : 10*(S+2*A*S^2*y) ≤ 11
  · have := mul_le_mul_of_nonneg_right h hu
    have := lower_endpoint hA hS hS1 hAS hy1
    grind
  · have := mul_nonneg (show 0 ≤ 10*(S+2*A*S^2*y)-11 by grind)
      (show 0 ≤ 1-2*y^2-u by grind)
    have := upper_endpoint hA hA1 hS hAS hy
    grind

end PPT.Analytic

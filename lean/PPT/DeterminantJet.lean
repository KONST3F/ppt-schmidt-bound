import PPT.AngularMode
import PPT.Analytic.Error

/-!
# Determinant jet estimates without analytic assumptions on the coefficients

The first three squared coefficient norms are compared against a
separate finite-Bessel or Parseval bound. The arguments below are just
polarization and Cauchy--Schwarz; neither the analytic estimate nor a
Taylor expansion of a determinant is asserted here.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open Lean.Grind.OrderedRing
open PPT.Bridge.Exchange
attribute [local instance] Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [PPT.Finite.Roots R]
variable {Θ : Type} {E : Average Θ K}

namespace Readout
variable (L : Readout K R)

def modulus (z : K) := PPT.Finite.Roots.root (L.re (sq z))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem modulus_nonneg (z : K) : 0 ≤ L.modulus z := PPT.Finite.Roots.nn _

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem modulus_sq (z : K) : (L.modulus z)^2 = L.re (sq z) :=
  PPT.Finite.Roots.sq _ (L.pos _ (Hermitian.cone_norm z))

theorem modulus_mul (z w : K) : L.modulus (z*w) = L.modulus z * L.modulus w := by
  apply Std.IsPartialOrder.le_antisymm
  · apply PPT.Finite.of_sq (mul_nonneg (L.modulus_nonneg z) (L.modulus_nonneg w))
    rw [L.modulus_sq,L.sq_product,show (L.modulus z*L.modulus w)^2 =
       (L.modulus z)^2*(L.modulus w)^2 by grind,L.modulus_sq,L.modulus_sq]
    exact le_refl _
  · apply PPT.Finite.of_sq (L.modulus_nonneg _)
    rw [L.modulus_sq,L.sq_product,show (L.modulus z*L.modulus w)^2 =
       (L.modulus z)^2*(L.modulus w)^2 by grind,L.modulus_sq,L.modulus_sq]
    exact le_refl _

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem modulus_neg (z : K) : L.modulus (-z) = L.modulus z := by
  have he : sq (-z) = sq z := by
    simp only [sq,PPT.Bridge.Harmonics.bar_neg]
    grind
  unfold modulus
  rw [he]

theorem modulus_square (z : K) :
    L.modulus (z*z) = L.re (sq z) := by
  rw [L.modulus_mul,show L.modulus z*L.modulus z = (L.modulus z)^2 by grind,L.modulus_sq]

theorem modulus_two : L.modulus (2:K) = 2 := by
  have h2 : bar (2:K) = 2 := by
    rw [show (2:K)=1+1 by grind,Hermitian.bar_add,Hermitian.bar_one]
  have hq : (L.modulus (2:K))^2 = (2:R)^2 := by
    rw [L.modulus_sq,sq,h2,L.real_mul _ _ h2,L.two]
    grind
  apply Std.IsPartialOrder.le_antisymm
  · apply PPT.Finite.of_sq (show (0:R) ≤ 2 by grind)
    rw [hq]
    exact le_refl _
  · apply PPT.Finite.of_sq (L.modulus_nonneg _)
    rw [hq]
    exact le_refl _

theorem modulus_add (T : TestMean E) (x y : K) :
    L.modulus (x+y) ≤ L.modulus x + L.modulus y := by
  have := T.triangle L (T.regular_const x) (T.regular_const y)
  simpa only [TestMean.rms,TestMean.mass,avg_const E T.unital,modulus] using this

theorem modulus_sub (T : TestMean E) (x y : K) :
    L.modulus (x-y) ≤ L.modulus x + L.modulus y := by
  simpa only [← show x-y=x+(-y) by grind,L.modulus_neg] using L.modulus_add T x (-y)

omit [PPT.Finite.Roots R] in
theorem sq_half_difference (x y d : K) (h : x-y = 2*d) :
    2*L.re (sq d) ≤ L.re (sq x) + L.re (sq y) := by
  have hpol : sq (x+y)+sq (x-y) = 2*(sq x+sq y) := by
    simp only [sq,Hermitian.bar_add,bar_sub]
    grind
  have h2 : bar (2:K) = 2 := by
    rw [show (2:K)=1+1 by grind,Hermitian.bar_add,Hermitian.bar_one]
  have hh := congrArg L.re hpol
  have hs : L.re (sq (2:K)) = 4 := by
    rw [sq,h2,L.real_mul _ _ h2,L.two]
    grind
  rw [h,sq_mul,L.add,L.real_mul _ _ h2,L.two,L.add,
    L.real_mul _ _ (Squares.norm (2:K)).real,hs] at hh
  have hp := L.pos _ (Hermitian.cone_norm (x+y))
  change 0 ≤ L.re (sq (x+y)) at hp
  change L.re (sq (x+y)) + 4*L.re (sq d) = 2*(L.re (sq x)+L.re (sq y)) at hh
  grind

/-- Parseval for the constant, linear, and quadratic coefficients
implies the second logarithmic derivative bound at the scaled radius.
The identity of a particular determinant derivative with this
expression is separate. -/
theorem tail_jet (T : TestMean E) (b c X η : K) (B : R)
    (hcoeff : 1+L.re (sq b)+L.re (sq c) ≤ B)
    (hX : b*b-2*c = (η*η)*X) :
    L.re (sq η)*L.modulus X ≤ B := by
  have ht := L.modulus_sub T (b*b) (2*c)
  rw [hX,L.modulus_mul (η*η) X,L.modulus_square η,L.modulus_mul 2 c,L.modulus_two,L.modulus_mul b b] at ht
  have ht' : L.re (sq η)*L.modulus X ≤ 2*L.modulus c+(L.modulus b)^2 := by
    have e : L.modulus b*L.modulus b+2*L.modulus c =
        2*L.modulus c+(L.modulus b)^2 := by grind
    rw [← e]
    exact ht
  have h := PPT.Analytic.coefficient_cost ht'
  rw [L.modulus_sq,L.modulus_sq] at h
  exact le_trans h hcoeff

/-- The two jets of the mixed determinant give a norm bound on the
half-differences, irrespective of how those jets were obtained. -/
theorem paired_jet (a b c d X Y η : K) (C : R)
    (h₁ : 1+ L.re (sq a)+L.re (sq c) ≤ C)
    (h₂ : 1+ L.re (sq b)+L.re (sq d) ≤ C)
    (hA : a-b = 2*(η*X))
    (hB : c-d = 2*((η*η)*Y)) :
    L.re (sq η)*(L.modulus X)^2 +
      (L.re (sq η))^2*(L.modulus Y)^2 ≤ C-1 := by
  have hu := L.sq_half_difference _ _ _ hA
  have hv := L.sq_half_difference _ _ _ hB
  simp only [L.sq_product] at hu hv
  simp only [L.modulus_sq]
  grind

/-- Equation (11) given the two coefficient estimates. The scale ξ
undoes normalization of the leading direction. No derivative rule for
the determinant or analytic Cauchy estimate is asserted. -/
theorem mixed_jet (T : TestMean E) (a b c d U V H η ξ : K) {C : R}
    (h₁ : 1+L.re (sq a)+L.re (sq c) ≤ C)
    (h₂ : 1+L.re (sq b)+L.re (sq d) ≤ C)
    (hA : a-b = 2*(η*V))
    (hB : c-d = 2*((η*η)*(U*V-H))) :
    (L.re (sq η))^2 * L.re (sq (ξ*H)) ≤
      (C-1)*(L.re (sq ξ) + L.re (sq η)*L.re (sq (ξ*U))) := by
  have hc := L.paired_jet a b c d V (U*V-H) η C h₁ h₂ hA hB
  have ht := L.modulus_sub T (U*V) (U*V-H)
  rw [L.modulus_mul,show U*V-(U*V-H)=H by grind] at ht
  have h := PPT.Analytic.mixed_cauchy (w := L.re (sq η))
    (p := L.re (sq ξ)) (A := L.modulus (ξ*U)) (T := L.modulus (ξ*H))
    (L.pos _ (Hermitian.cone_norm _)) (L.pos _ (Hermitian.cone_norm _))
    (L.modulus_nonneg _) ht hc
    (by rw [L.modulus_sq,L.sq_product,L.modulus_sq])
    (by rw [L.modulus_sq,L.sq_product,L.modulus_sq])
  simpa only [L.modulus_sq] using h

end Readout
end
end PPT.Inertia


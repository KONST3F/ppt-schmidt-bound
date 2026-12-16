import PPT.Analytic.Sums

/-!
# Scalar consequences of the averaged spectral count

All energies and traces here have been divided by d². Write `x=1/d`,
`j=v²/d²`, `T=E|t|²/d²`, `H=Σ bᵢ E|hᵢ|²/d²`, `P=tr(PS)/d²`,
and `U=S₀/d²`. The spectral count and the two traces are inputs; the
positive-eigenvalue Cauchy estimate, the tangent and the deductions from
the energy bounds are proved below.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Each diagonal position contributes one positive eigenvalue, as does
each unordered distinct pair in the same sign class. -/
theorem positive_count {p n a b k x : R} (ha : 2*a = p*(p-1)) (hb : 2*b = n*(n-1))
    (hk : k = p+n+a+b) (hx : (p+n)*x = 1) :
    4*k*x^2 = 1+(p-n)^2*x^2+2*x := by
  have := congrArg (fun z => z*x^2) ha
  have := congrArg (fun z => z*x^2) hb
  have := congrArg (fun z => z*x^2) hk
  have := congrArg (fun z => z^2) hx
  have := congrArg (fun z => z*x) hx
  grind

/-- Inertia and trace inputs. The list consists of the positive
eigenvalues of the congruence by the square root of the PPT matrix.
The inequality for their squared sum is the convexity input. -/
def Spectrum (x β j T H P U : R) : Prop :=
  ∃ (L : List R) (u v : R),
    4*(L.length : R)*x^2 = 1+j+2*x ∧
    P ≤ x^2 * total L id ∧ x^2 * total L (fun t => t^2) ≤ U ∧
    u+v = 1+T ∧ v ≤ u ∧ P = u+(1-β)*v+H

theorem spectrum_bounds {x β j T H P U : R}
    (hβ : 0 ≤ β) (hb : β ≤ 1) (hj : 0 ≤ j) (hT : j ≤ T) (hH : 0 ≤ H)
    (h : Spectrum x β j T H P U) :
    0 ≤ U ∧ (2-β)*(1+T)+2*H ≤ 2*P ∧ 4*P^2 ≤ (1+j+2*x)*U := by
  obtain ⟨L,u,v,hk,htr,hhs,hs,hv,hp⟩ := h
  have hsq := sq_nonneg (a := x)
  have he := total_nn L (f := fun t => t^2) (fun _ _ => sq_nonneg)
  have hu := mul_nonneg hsq he
  have hlo : (2-β)*(1+T)+2*H ≤ 2*P := by
    have := mul_le_mul_of_nonneg_left hv hβ
    have := congrArg (fun z => z*β) hs
    grind
  have hP : 0 ≤ P := by
    have := mul_nonneg (show 0 ≤ 2-β by grind) (show 0 ≤ 1+T by grind)
    grind
  refine ⟨by grind,hlo,?_⟩
  have ht := to_sq hP htr
  have h4 := mul_le_mul_of_nonneg_left (sum_squared L (id : R → R)) (mul_nonneg hsq hsq)
  have hks := mul_le_mul_of_nonneg_left hhs
    (mul_nonneg (natCast_nonneg (a := L.length)) hsq)
  have := congrArg (fun z => z*U) hk
  simp only [id] at h4
  -- Keep the identity function in the first occurrence of the total.
  change x^2*x^2*(total L id)^2 ≤ x^2*x^2*((L.length : R)*total L (fun t => t^2)) at h4
  grind

/-- The tangent estimate before subtracting the nonconstant modes. -/
theorem tangent_pressure {x β j T H P U : R}
    (hβ : 0 ≤ β) (hb : β ≤ 1) (hj : 0 ≤ j) (hT : j ≤ T) (hH : 0 ≤ H)
    (h : Spectrum x β j T H P U) :
    (2-β)^2*(1+j)^2 + 2*(2-β)^2*(1+j)*(T-j) + 4*(2-β)*(1+j)*H ≤
      (1+j+2*x)*U := by
  obtain ⟨_,hlo,hup⟩ := spectrum_bounds hβ hb hj hT hH h
  have := mul_le_mul_of_nonneg_left hlo
    (mul_nonneg (show 0 ≤ 2-β by grind) (show 0 ≤ 1+j by grind))
  have := sq_nonneg (a := 2*P-(2-β)*(1+j))
  grind

/-- Normalized energy inputs. `D` is the head derivative energy, `Y`
the weighted mixed derivative energy and `W` the tail--tail energy.
The two coefficients `A,B` specify the allowable subtraction. -/
def EnergyBounds (β m T j H U Z C g A B : R) : Prop :=
  ∃ D Y W : R,
    U ≤ 2+2*T+D-g+2*H+2*Y+W ∧ D ≤ Z+A*(T-j) ∧
    10*Y ≤ 10*β*C+B*H ∧ 100*W ≤ 739*β^2*m^2

/-- The sharpened pressure bound used in the intermediate dimensions.
Here `B=17` encodes the coefficient `1.7` after division by ten. -/
theorem sharpened_pressure {x β m j T H P U Z C g A : R}
    (hx : 0 ≤ x) (h6 : 6*x ≤ 1) (hβ : 0 ≤ β) (h5 : 5*β ≤ 1)
    (hj : 0 ≤ j) (hT : j ≤ T) (hH : 0 ≤ H)
    (hA : (A+2)*(1+2*x) ≤ 2*(2-β)^2) (hA0 : 0 ≤ A+2)
    (h : Spectrum x β j T H P U)
    (he : EnergyBounds β m T j H U Z C g A 17) :
    100*(2-β)^2*(1+j)^2 ≤
      (1+j+2*x)*(200*(1+j)+100*Z-100*g+200*β*C+739*β^2*m^2) := by
  obtain ⟨D,Y,W,hU,hD,hY,hW⟩ := he
  have htan := tangent_pressure hβ (by grind) hj hT hH h
  have ht : (A+2)*(1+j+2*x) ≤ 2*(2-β)^2*(1+j) := by
    have := mul_le_mul_of_nonneg_right hA (show 0 ≤ 1+j by grind)
    have := mul_nonneg (mul_nonneg hA0 hx) hj
    grind
  have hh : 54*(1+j+2*x) ≤ 40*(2-β)*(1+j) := by
    have := mul_le_mul_of_nonneg_right h5 hj
    grind
  have := mul_le_mul_of_nonneg_right ht (show 0 ≤ T-j by grind)
  have := mul_le_mul_of_nonneg_right hh hH
  have heU : 100*U ≤ 200*(1+j)+100*Z-100*g+200*β*C+739*β^2*m^2+
      100*(A+2)*(T-j)+540*H := by grind
  have := mul_le_mul_of_nonneg_left heU (show 0 ≤ 1+j+2*x by grind)
  grind

/-- For the analytic cutoff we may omit all savings, enlarge the
denominator, and absorb the whole mixed zeroth-order energy into
`q = 1+T+H`. This does not require the sharper Fourier seminorm. -/
theorem raw_pressure {x β m j T H P U Z C : R}
    (hβ : 0 ≤ β) (hb : β ≤ 1) (hj : 0 ≤ j) (hT : j ≤ T) (hH : 0 ≤ H)
    (hx : 0 < x)
    (h : Spectrum x β j T H P U)
    (he : EnergyBounds β m T j H U Z C 0 0 0) :
    100*(2-β)^2*(1+T+H)^2 ≤
      (1+T+H+2*x)*(200*(1+T+H)+100*Z+200*β*C+739*β^2*m^2) := by
  obtain ⟨D,Y,W,hU,hD,hY,hW⟩ := he
  obtain ⟨hu,hlo,hup⟩ := spectrum_bounds hβ hb hj hT hH h
  have hq := mul_nonneg (show 0 ≤ 2-β by grind) (show 0 ≤ 1+T+H by grind)
  have hβH := mul_nonneg hβ hH
  have := to_sq hq (show (2-β)*(1+T+H) ≤ 2*P by grind)
  have := mul_le_mul_of_nonneg_right (show 1+j+2*x ≤ 1+T+H+2*x by grind) hu
  have heU : 100*U ≤ 200*(1+T+H)+100*Z+200*β*C+739*β^2*m^2 := by grind
  have := mul_le_mul_of_nonneg_left heU (show 0 ≤ 1+T+H+2*x by grind)
  grind

end PPT.Analytic

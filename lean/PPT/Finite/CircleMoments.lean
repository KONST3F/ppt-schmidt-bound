import PPT.Finite.CircleRat

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Moment controls for the Taylor coefficients of rational functions
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}
variable (A : Angles E) (L : Readout K R) (hR : Arch R)

namespace CircleRat

include hR in
theorem second_mean (f : CircleRat K) (hf : Good L f) :
    coefficientAt A (fun t => val (circle A t) f) 2 = val 0 f.rem := by
  have he (t : Θ) : bar (circle A t)^2 * val (circle A t) f =
      val 0 f*bar (circle A t)^2 + deriv f*bar (circle A t) + val (circle A t) f.rem := by
    rw [jet A L f hf]
    have hu := circle_unit A t
    unfold sq at hu
    grind
  unfold coefficientAt
  simp only [he,E.add,E.scale]
  have h1 : E.eval (fun t => bar (circle A t))=0 := by
    have hh := circle_negative A 0
    change E.eval (fun t => bar (circle A t)^1)=0 at hh
    simpa only [Semiring.pow_one] using hh
  have h2 := circle_negative A 1
  change E.eval (fun t => bar (circle A t)^2)=0 at h2
  rw [h2,h1,Semiring.mul_zero,Semiring.mul_zero,AddCommMonoid.zero_add,
    AddCommMonoid.zero_add,constant_mean A L hR f.rem (rem_good L f hf)]

include hR in
theorem bessel_three (f : CircleRat K) (hf : Good L f) :
    L.re (sq (val 0 f)) + L.re (sq (deriv f)) + L.re (sq (val 0 f.rem)) ≤
      L.re (mass E (fun t => val (circle A t) f)) := by
  have hc : coefficientAt A (fun t => val (circle A t) f) 0 = val 0 f := by
    simp only [coefficientAt,Semiring.pow_zero,Semiring.one_mul,constant_mean A L hR f hf]
  have hb := circle_bessel_three A L (fun t => val (circle A t) f) (regular_val A L f hf)
  rwa [hc,derivative_mean A L hR f hf,second_mean A L hR f hf] at hb

include hR in
theorem derivative_le (hM : MeanPointwise A L) (f : CircleRat K) (hf : Good L f)
    (b : K) (hb : ∀ t, L.re (bar (circle A t)*val (circle A t) f) ≤ L.re b) :
    L.re (deriv f) ≤ L.re b := by
  have he := hM (fun t => b-bar (circle A t)*val (circle A t) f)
    (A.toTestMean.sub (A.regular_const _) (A.mul (A.conj (circle_regular A)) (regular_val A L f hf)))
    (by intro t; rw [L.sub]; have := hb t; grind)
  rw [avg_sub,avg_const E A.unital,L.sub] at he
  have hx := derivative_mean A L hR f hf
  unfold coefficientAt at hx
  simp only [Semiring.pow_one] at hx
  rw [hx] at he
  grind

omit [Hermitian K] in
def power (f : CircleRat K) : Nat → CircleRat K
  | 0 => constant 1
  | k+1 => mul (power f k) f

omit [Hermitian K] in
theorem val_power (f : CircleRat K) (k : Nat) (z : K) :
    val z (power f k) = val z f ^ k := by
  induction k with
  | zero => exact (Semiring.pow_zero _).symm
  | succ k ih => simp only [power,val,ih,Semiring.pow_succ]

omit [Hermitian K] in
theorem deriv_power (f : CircleRat K) (k : Nat) :
    deriv (power f (k+1)) = (k+1:Nat)*val 0 f^k*deriv f := by
  induction k with
  | zero => simp only [power,deriv,val,Semiring.pow_zero]; grind
  | succ k ih =>
    change deriv (.mul (power f (k+1)) f) = _
    rw [deriv,ih,val_power,Semiring.pow_succ,Semiring.natCast_succ]
    grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem good_power (f : CircleRat K) (hf : Good L f) (k : Nat) : Good L (power f k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih,hf⟩

end CircleRat
end Phase

end
end PPT.Finite

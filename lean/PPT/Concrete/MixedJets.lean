
import PPT.Concrete.PointwiseTail
import PPT.DeterminantJet

/-! Half-differences of the two damped determinant jets. -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia
noncomputable section

variable {n : ℕ}

def scaledFirst (R B : CMat n) (b : ℂ) (η : ℝ) :=
  (η:ℂ)*((R*B).trace-b)

def scaledSecond (R B : CMat n) (b : ℂ) (η : ℝ) :=
  ((η:ℂ)^2/2)*(((R*B).trace-b)^2-((R*B)*(R*B)).trace)

theorem scaledBessel (R B : CMat n) (b : ℂ) (η : ℝ) :
    1+Complex.normSq (scaledFirst R B b η)+Complex.normSq (scaledSecond R B b η) ≤
      avgReal (fun t => Complex.normSq (analyticLine (R*B) b (wave η t))) := by
  have hh := damped_circle_bessel (R*B) b η
  unfold scaledFirst scaledSecond
  simp only [Complex.normSq_mul,Complex.normSq_div,map_pow,Complex.normSq_ofReal] 
  rw [show Complex.normSq (2:ℂ)=4 by norm_num [Complex.normSq_apply]]
  convert hh using 1; ring

theorem mixed_two_jets (R U V : CMat n) (b c : ℂ) (η ξ K : ℝ)
    (h₁ : 1+Complex.normSq (scaledFirst R (U+V) (b+c) η)+
      Complex.normSq (scaledSecond R (U+V) (b+c) η) ≤ K)
    (h₂ : 1+Complex.normSq (scaledFirst R (U-V) (b-c) η)+
      Complex.normSq (scaledSecond R (U-V) (b-c) η) ≤ K) :
    let ell := (R*U).trace-b
    η^4*ξ^2*Complex.normSq (resolventTracePair R U V) ≤
      (K-1)*(ξ^2+η^2*ξ^2*Complex.normSq ell) := by
  let L := complexCoordinates.toReadout
  let ep := (R*U).trace-b
  let ev := (R*V).trace-c
  let T := resolventTracePair R U V
  let A := scaledFirst R (U+V) (b+c) η
  let B := scaledFirst R (U-V) (b-c) η
  let C := scaledSecond R (U+V) (b+c) η
  let D := scaledSecond R (U-V) (b-c) η
  have hp : (R*(U+V)).trace-(b+c)=ep+ev := by
    simp only [Matrix.mul_add,Matrix.trace_add,ep,ev]
    ring
  have hm : (R*(U-V)).trace-(b-c)=ep-ev := by
    simp only [Matrix.mul_sub,Matrix.trace_sub,ep,ev]
    ring
  have hA : A-B=2*((η:ℂ)*ev) := by
    unfold A B scaledFirst
    rw [hp,hm]
    ring
  have hB : C-D=2*(((η:ℂ)*(η:ℂ))*(ep*ev-T)) := by
    unfold C D scaledSecond
    rw [hp,hm]
    have hpol := resolventTracePair_polarize R U V
    unfold resolventTracePair at hpol
    dsimp only [T,resolventTracePair]
    linear_combination (-((η:ℂ)^2)/2)*hpol
  have h₁' : 1+L.re (PPT.Trace.sq A)+L.re (PPT.Trace.sq C) ≤ K := by
    change 1+(PPT.Trace.sq A).re+(PPT.Trace.sq C).re ≤ _
    simpa only [square_complex,Complex.ofReal_re] using h₁
  have h₂' : 1+L.re (PPT.Trace.sq B)+L.re (PPT.Trace.sq D) ≤ K := by
    change 1+(PPT.Trace.sq B).re+(PPT.Trace.sq D).re ≤ _
    simpa only [square_complex,Complex.ofReal_re] using h₂
  have hh := L.mixed_jet ordinaryAngles.toTestMean A B C D ep ev T (η:ℂ) (ξ:ℂ) h₁' h₂' hA hB
  change ((PPT.Trace.sq (η:ℂ)).re)^2*(PPT.Trace.sq ((ξ:ℂ)*T)).re ≤
    (K-1)*((PPT.Trace.sq (ξ:ℂ)).re+(PPT.Trace.sq (η:ℂ)).re*
      (PPT.Trace.sq ((ξ:ℂ)*ep)).re) at hh
  simp only [square_complex,Complex.ofReal_re,Complex.normSq_mul,Complex.normSq_ofReal] at hh
  convert hh using 1 <;> ring

end
end PPT.Concrete


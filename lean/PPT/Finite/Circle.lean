import PPT.Finite.WaveMatrix

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Coefficient extraction using a unital circular mean

The unit wave is the even angular harmonic. Its powers are orthogonal,
so the ordinary finite Bessel inequality follows from variance without
invoking integration of an infinite series.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}
variable (A : Angles E)

def circle (t : Θ) : K := A.w true t

theorem circle_regular : A.regular (circle A) := A.regular_w true
theorem circle_unit (t : Θ) : sq (circle A t)=1 := A.unit_w true t

theorem circle_positive (k : Nat) :
    E.eval (fun t => circle A t^(k+1))=0 := A.harmonic true k

theorem circle_bar (t : Θ) : bar (circle A t) = A.w false t := by
  unfold circle Angles.w
  rw [PPT.Bridge.Harmonics.bar_pow,A.opposite (by decide : true ≠ false)]

theorem circle_negative (k : Nat) :
    E.eval (fun t => bar (circle A t)^(k+1))=0 := by
  simp only [circle_bar]
  exact A.harmonic false k

def coefficientAt (f : Θ → K) (j : Nat) :=
  E.eval (fun t => bar (circle A t)^j*f t)

theorem circle_orthogonality (j k : Nat) :
    coefficientAt A (fun t => circle A t^k) j = if j=k then 1 else 0 := by
  unfold coefficientAt
  rcases Nat.lt_trichotomy j k with h | h | h
  · have hh (t : Θ) : bar (circle A t)^j*circle A t^k = circle A t^(k-j) := by
      have hp : circle A t^k = circle A t^j*circle A t^(k-j) := by
        rw [← Semiring.pow_add,Nat.add_sub_of_le (Nat.le_of_lt h)]
      rw [hp,← Semiring.mul_assoc,← PPT.Bridge.Harmonics.bar_pow]
      have hu := unit_power (circle_unit A t) j
      unfold sq at hu
      rw [CommSemiring.mul_comm _ (circle A t^j),hu,Semiring.one_mul]
    rw [show (fun t => _) = (fun t => circle A t^(k-j)) from funext hh,
      show k-j = (k-j-1)+1 by omega, circle_positive A,ite_eq_right (by omega)]
  · subst k
    have hh (t : Θ) : bar (circle A t)^j*circle A t^j=1 := by
      rw [← PPT.Bridge.Harmonics.bar_pow]
      rw [CommSemiring.mul_comm]
      exact unit_power (circle_unit A t) j
    rw [show (fun t => bar (circle A t)^j*circle A t^j) = (fun _ => 1) from funext hh,A.unital,ite_eq_left rfl]
  · have hh (t : Θ) : bar (circle A t)^j*circle A t^k = bar (circle A t)^(j-k) := by
      have hp : bar (circle A t)^j = bar (circle A t)^k*bar (circle A t)^(j-k) := by
        rw [← Semiring.pow_add,Nat.add_sub_of_le (Nat.le_of_lt h)]
      rw [hp,show bar (circle A t)^k * bar (circle A t)^(j-k) * circle A t^k =
          (bar (circle A t)^k * circle A t^k) * bar (circle A t)^(j-k) by grind,
        ← PPT.Bridge.Harmonics.bar_pow _ k]
      have hu := unit_power (circle_unit A t) k
      unfold sq at hu
      rw [CommSemiring.mul_comm _ (circle A t^k),hu,Semiring.one_mul]
    rw [show (fun t => _) = (fun t => bar (circle A t)^(j-k)) from funext hh,
      show j-k = (j-k-1)+1 by omega, circle_negative A,ite_eq_right (by omega)]

theorem coeff_sub (f g : Θ → K) (j : Nat) :
    coefficientAt A (fun t => f t-g t) j = coefficientAt A f j - coefficientAt A g j := by
  unfold coefficientAt
  have he (t : Θ) : bar (circle A t)^j*(f t-g t) =
       bar (circle A t)^j*f t - bar (circle A t)^j*g t := by grind
  simp only [he,avg_sub]

theorem coeff_scaled (x : K) (f : Θ → K) (j : Nat) :
    coefficientAt A (fun t => x*f t) j = x*coefficientAt A f j := by
  unfold coefficientAt
  have he (t : Θ) : bar (circle A t)^j*(x*f t) = x*(bar (circle A t)^j*f t) := by grind
  simp only [he,E.scale]

def strip (f : Θ → K) (j : Nat) (t : Θ) :=
  f t - coefficientAt A f j * circle A t^j

theorem strip_orthogonality (f : Θ → K) (j k : Nat) :
    coefficientAt A (strip A f j) k =
      coefficientAt A f k - coefficientAt A f j*(if k=j then 1 else 0) := by
  unfold strip
  rw [coeff_sub,coeff_scaled,circle_orthogonality]

theorem strip_regular (f : Θ → K) (hf : A.regular f) (j : Nat) :
    A.regular (strip A f j) :=
  A.toTestMean.sub hf (A.mul (A.regular_const _) (A.toTestMean.power (circle_regular A) j))

theorem strip_mass (f : Θ → K) (hf : A.regular f) (j : Nat) :
    mass E f = sq (coefficientAt A f j) + mass E (strip A f j) := by
  have he : f = (fun t => circle A t^j*coefficientAt A f j + strip A f j t) := by
    funext t
    unfold strip
    grind
  have ho : E.eval (fun t => bar (circle A t^j)*strip A f j t)=0 := by
    change E.eval (fun t => bar (circle A t^j)*strip A f j t)=0
    simp only [PPT.Bridge.Harmonics.bar_pow]
    change coefficientAt A (strip A f j) j = _
    rw [strip_orthogonality,ite_eq_left rfl]
    grind
  have hp := split_projection A.toTestMean (fun t => circle A t^j) (strip A f j)
    (A.toTestMean.power (circle_regular A) j) (strip_regular A f hf j)
    (fun t => unit_power (circle_unit A t) j) ho (coefficientAt A f j)
  rwa [← he] at hp

variable (L : Readout K R)

theorem circle_bessel_three (f : Θ → K) (hf : A.regular f) :
    L.re (sq (coefficientAt A f 0)) + L.re (sq (coefficientAt A f 1)) +
      L.re (sq (coefficientAt A f 2)) ≤ L.re (mass E f) := by
  let f0 := strip A f 0
  let f1 := strip A f0 1
  let f2 := strip A f1 2
  have h0 := strip_mass A f hf 0
  have h1 := strip_mass A f0 (strip_regular A f hf 0) 1
  have h2 := strip_mass A f1 (strip_regular A f0 (strip_regular A f hf 0) 1) 2
  change _ = _ + mass E f0 at h0
  change _ = _ + mass E f1 at h1
  change _ = _ + mass E f2 at h2
  have h10 (j : Nat) (hj : 0 < j) : coefficientAt A f0 j = coefficientAt A f j := by
    unfold f0
    rw [strip_orthogonality,ite_eq_right (by omega)]
    grind
  have h21 : coefficientAt A f1 2 = coefficientAt A f 2 := by
    unfold f1
    rw [strip_orthogonality,ite_eq_right (by decide : 2 ≠ 1),h10 2 (by decide)]
    grind
  rw [h10 1 (by decide)] at h1
  rw [h21] at h2
  have hf2 := strip_regular A f1 (strip_regular A f0 (strip_regular A f hf 0) 1) 2
  have hp := L.pos _ (A.positive hf2).cone
  change 0 ≤ L.re (mass E f2) at hp
  rw [h0,h1,h2]
  simp only [L.add]
  grind

/-- Order preservation is needed only for regular tests in the given mean. -/
def MeanPointwise : Prop :=
  ∀ f : Θ → K, A.regular f → (∀ t, 0 ≤ L.re (f t)) → 0 ≤ L.re (E.eval f)

theorem mass_upper (hM : MeanPointwise A L) (f : Θ → K) (hf : A.regular f) (b : K)
    (hb : ∀ t, L.re (sq (f t)) ≤ L.re b) :
    L.re (mass E f) ≤ L.re b := by
  have he := hM (fun t => b-sq (f t))
    (A.toTestMean.sub (A.regular_const _) (A.mul hf (A.conj hf))) (by
      intro t
      rw [L.sub]
      have := hb t
      grind)
  rw [avg_sub,avg_const E A.unital,L.sub] at he
  unfold mass
  grind

end Phase

end
end PPT.Finite

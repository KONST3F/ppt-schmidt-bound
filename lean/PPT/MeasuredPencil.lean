import PPT.AngularEnergy

/-!
# Measured upper bounds for the common pencil

This file introduces no independent scalar energy variables. All four
analytic estimates are about explicit means formed from a single pencil.
The actual estimates remain inputs to the theorem.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
open PPT.Finite.Roots (root)
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I Θ : Type} {n m v : Nat}

namespace BalancedInput
variable [PPT.Finite.Roots R] (H : BalancedInput K R Θ n m)

theorem gain_nonnegative (hd : 6 ≤ n) (Z : Θ → Matrix n K)
    (h : H.Rotation Z) (hv : H.PositiveCosts) :
    0 ≤ (2*H.β-H.β^2)*H.gain Z := by
  have hβ : 0 ≤ H.β := (leading_scalars H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd
    H.largest H.normalized H.phase H.orientation).1
  have hβ1 : H.β ≤ 1 := by
    have hz : 0 ≤ weight H.coord.toReadout H.amp 0 := H.coord.pos _ (Hermitian.cone_norm _)
    unfold β
    grind
  have hp := mul_nonneg hβ (show 0 ≤ 2-H.β by grind)
  apply mul_nonneg (by grind)
  have he (t : Θ) : traceMass (H.B t) + coupling (Z t) (H.B t) =
       coupling (H.A t) (H.B t) + coupling (H.B t) (H.B t) := ((h t).row _).symm
  unfold gain
  simp only [he,mean_add]
  have h1 := (H.cost_nonnegative hv).1
  have h2 := mean_nonneg H.coord.toReadout H.E n (fun t => coupling (H.B t) (H.B t))
    (hv (H.Y 0) (H.Y 0))
  unfold costAB at h1
  grind

/-- All analytic estimates needed in the intermediate dimensions,
apart from the common tail estimate. -/
def FiniteMeasured (Z : Θ → Matrix n K) : Prop :=
  let D := (n:R)
  let δ := defect H.coord (H.Y 0)
  let M := PPT.Finite.traceBudget (n:R) H.β δ
  PPT.Finite.saving D H.β (root H.α) ≤ (2*H.β-H.β^2)*H.gain Z ∧
  ∀ v : Nat, v ≤ n → v%2 = n%2 → ((plusCount H.side:R)-(minusCount H.side:R))^2 = (v:R)^2 →
    H.derivative Z ≤ PPT.Finite.majorantHead D (PPT.Finite.count n v) H.β δ +
      PPT.Finite.weight D H.β*(H.T-H.J) ∧
    ∃ C : R, 10*H.mixed Z ≤ 10*H.β*C + 17*H.tail ∧
      PPT.Finite.MixedEstimates n v H.β δ (realTrace H.coord (H.Y 0)) M C

/-- Above the cutoff the gain need not be estimated, and neither of
the positive mode subtractions is needed. -/
def LargeMeasured (Z : Θ → Matrix n K) : Prop :=
  let ξ := 1/(n:R)
  let μ := traceMagnitude H.coord (H.Y 0)
  let r := imTrace H.coord (H.Y 0) ξ
  ∃ D C : R, H.derivative Z ≤ D ∧ H.mixed Z ≤ H.β*C ∧
    (PPT.Analytic.Head ξ H.α (rootMoment H.α) D ∨ PPT.Analytic.ModeData ξ H.α D) ∧
    PPT.Analytic.Mixed ξ H.α (root H.α) (rootMoment H.α) μ r C

def TailBound : Prop := 100*H.rest ≤ 739*H.β^2*(rootMoment H.α)^2

def Measured (Z : Θ → Matrix n K) : Prop :=
  if n ≤ 31 then H.FiniteMeasured Z else H.LargeMeasured Z

theorem finite_upper_of_measured (hd : 6 ≤ n) (Z : Θ → Matrix n K)
    (h : H.Rotation Z) (hv : H.PositiveCosts) (hw : H.TailBound)
    (hu : H.FiniteMeasured Z) : H.FiniteUpper := by
  obtain ⟨hg,hm⟩ := hu
  intro v hv' hpar he
  obtain ⟨hh,C,h₁,h₂⟩ := hm v hv' hpar he
  exact ⟨C,H.energy_bounds hd Z h hv hh h₁ hw hg,h₂⟩

theorem large_upper_of_measured (hd : 6 ≤ n) (Z : Θ → Matrix n K)
    (h : H.Rotation Z) (hv : H.PositiveCosts) (hw : H.TailBound)
    (hu : H.LargeMeasured Z) : H.LargeUpper := by
  obtain ⟨D,C,h₁,h₂,hhead,hmix⟩ := hu
  have hh : H.derivative Z ≤ D+0*(H.T-H.J) := by grind
  have hm : 10*H.mixed Z ≤ 10*H.β*C + 0*H.tail := by grind
  exact ⟨D,C,H.energy_bounds hd Z h hv hh hm hw (H.gain_nonnegative hd Z h hv),hhead,hmix⟩

/-- Conditional exclusion with the complete measured energy identity.
Only the upper estimates for the actual traces still enter, rather
than an abstract pressure, spectral count or energy decomposition. -/
theorem energy_exclusion (hd : 6 ≤ n) (Z : Θ → Matrix n K)
    (h : H.Rotation Z) (hv : H.PositiveCosts) (hw : H.TailBound)
    (hu : H.Measured Z) : False := by
  apply H.exclusion hd
  unfold Measured at hu
  unfold Upper
  split
  · rw [ite_eq_left (by omega)] at hu
    exact H.finite_upper_of_measured hd Z h hv hw hu
  · rw [ite_eq_right (by omega)] at hu
    exact H.large_upper_of_measured hd Z h hv hw hu

end BalancedInput
end
end PPT.Inertia


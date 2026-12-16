import PPT.Finite.PhaseSamples

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Finite-range conclusion with measured angular inputs

Each remaining bound uses the same matrix-valued family and angular
average. No discretization of the angular variable is required.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Roots
open PPT.Bridge.ResolventCount
variable {K : Type} [Field K] [Hermitian K] {n m : Nat}
variable {Θ : Type} [Roots R] (H : BalancedInput K R Θ n m)

def HeadTest (Z : Θ → Matrix n K) : Prop :=
  ∀ v : Nat, v ≤ n → v%2=n%2 →
    ((plusCount H.side:R)-(minusCount H.side:R))^2 = (v:R)^2 →
    H.derivative Z ≤ majorantHead (n:R) (count n v) H.β (defect H.coord (H.Y 0)) +
      PPT.Finite.weight (n:R) H.β*(H.T-H.J)

def GainTest (Z : Θ → Matrix n K) : Prop :=
  saving (n:R) H.β (root H.α) ≤ (2*H.β-H.β^2)*H.gain Z

def RestTest : Prop :=
  100*H.rest ≤ 739*H.β^2*(rootMoment H.α)^2

def TailTest (Z : Θ → Matrix n K) : Prop :=
  ∀ B, Tail H.coord H.Y B → DiskEstimate H.coord (H.Y 0) B
    (mixedPayoff H.coord H.E H.A (product H.A Z) B)

theorem measured_energy (hd : 6 ≤ n) (hc : Complete H.coord)
    (Z : Θ → Matrix n K) (hr : H.Rotation Z) (hp : H.PositiveCosts)
    (hh : HeadTest H Z) (hg : GainTest H Z) (hw : RestTest H) :
    IndexedEnergy H (H.mixed Z - 17/10*H.tail) := by
  let q := H.mixed Z - 17/10*H.tail
  let C := q/H.β
  have heq : H.β*C = q := by
    by_cases hz : H.β=0
    · have hq : q=0 := (samples_paid H hc Z).symm.trans
        (mixed_zero H _ _ _ _ _ hz)
      grind
    · unfold C
      rw [CommSemiring.mul_comm,Field.div_mul_cancel hz]
  have hm : 10*H.mixed Z ≤ 10*H.β*C+17*H.tail := by
    rw [Semiring.mul_assoc,heq]
    unfold q
    grind
  intro v hv hpar hi
  obtain ⟨d,y,w,h₁,h₂,h₃,h₄⟩ :=
    H.energy_bounds hd Z hr hp (hh v hv hpar hi) hm hw hg
  rw [Semiring.mul_assoc (10:R) H.β,heq] at h₃
  exact ⟨d,y,w,h₁,h₂,h₃,h₄⟩

theorem finite_measured_exclusion (hd : 6 ≤ n) (hd' : n ≤ 31)
    (hc : Complete H.coord) (Z : Θ → Matrix n K)
    (hr : H.Rotation Z) (hp : H.PositiveCosts)
    (hh : HeadTest H Z) (hg : GainTest H Z) (hw : RestTest H)
    (hdet : DeterminantTest H (H.mixed Z - 17/10*H.tail)) (ht : TailTest H Z) : False := by
  apply finite_pencil_exclusion H hd hd' hc (grid n)
      (coefficients H.coord H.E H.A (product H.A Z)) Prod.fst leftTest rightTest
  · rw [samples_paid H hc Z]
    exact measured_energy H hd hc Z hr hp hh hg hw
  · rw [samples_paid H hc Z]
    exact hdet
  · intro B hB
    rw [← mixed_expansion H.coord hc]
    exact ht B hB

end Phase

end
end PPT.Finite

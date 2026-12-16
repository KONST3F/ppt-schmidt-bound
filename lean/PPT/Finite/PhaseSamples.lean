import PPT.Finite.PhaseAverage
import PPT.AngularEnergy

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Angular measurements of the tail

The signed quadratic functional used for the phase charts is
exactly the measured mixed row minus the derivative allowance.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace PPT.Bridge.Exchange
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {n m : Nat}

def product (A Z : Θ → Matrix n K) (t : Θ) := mul (Frame.fin n) (A t) (Z t)

theorem sample_mixed (Y A Z : Matrix n K) (a : K) :
    coupling Z (mul (Frame.fin n) (smul a Y) A) =
      sq a * sq (center (mul (Frame.fin n) A Z) Y) := by
  unfold coupling traceMass center
  rw [smul_mul,mul_smul,tr_smul,sq_mul,← PPT.Trace.mul_assoc,tr_cycle,PPT.Trace.mul_assoc]

theorem sample_trace (Y A : Matrix n K) (a : K) :
    sq (tr (Frame.fin n) (mul (Frame.fin n) (smul a Y) A)) =
      sq a * sq (center A Y) := by
  unfold center
  rw [smul_mul,tr_smul,sq_mul,tr_cycle]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem average_weight (L : Coordinates K R) (E : Average Θ K) (A : Θ → Matrix n K)
    (w : Fin m → K) (Y : Fin m → Matrix n K) (s : List (Fin m)) :
    L.re (E.eval (fun θ => PPT.total s (fun i => sq (w i)*sq (center (A θ) (Y i))))) =
      PPT.Analytic.total s (fun i =>
        PPT.Inertia.weight L.toReadout w i * meanSquare L E A (Y i)) := by
  rw [E.total_comm,L.toReadout.total_real]
  apply congrArg (PPT.Analytic.total _)
  funext i
  rw [E.scale,L.real_mul _ _ (Squares.norm (w i)).real]
  rfl

variable (H : BalancedInput K R Θ n m)

theorem samples_paid (hc : Complete H.coord) (Z : Θ → Matrix n K) :
    mixedWeight H (grid n) (coefficients H.coord H.E H.A (product H.A Z))
      Prod.fst leftTest rightTest = H.mixed Z - 17/10*H.tail := by
  unfold mixedWeight BalancedInput.mixed mean BalancedInput.X mixedRow
    tailProducts BalancedInput.tail tailTrace measuredTrace traceScore weightedTail
  simp only [← mixed_expansion H.coord hc, sample_mixed, sample_trace]
  rw [average_weight H.coord H.E (fun t => mul (Frame.fin n) (H.A t) (Z t)),average_weight H.coord H.E H.A]
  rw [← PPT.Analytic.total_scale,← PPT.Analytic.total_scale,← PPT.Analytic.total_scale,
    ← PPT.Analytic.total_sub]
  apply congrArg (PPT.Analytic.total _)
  funext i
  unfold mixedPayoff product
  grind

end Phase

end
end PPT.Finite

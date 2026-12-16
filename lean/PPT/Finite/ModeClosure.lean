import PPT.Finite.ModeDisk
import PPT.Finite.GainAngles

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Finite-range conclusion from spectral primitive data

The mixed disk inequality is a consequence, not an input. Its remaining
analytic input is separated into finite-band domination and boundary
support for the same coefficients.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {n m : Nat}
variable [Roots R] (H : BalancedInput K R Θ n m) (A : Angles H.E)

def TailBands (Z : Θ → Matrix n K) : Prop :=
  ∀ B, Tail H.coord H.Y B → BandData H.coord (H.Y 0) B
    (mixedPayoff H.coord H.E H.A (product H.A Z) B)

theorem tail_of_bands (Z : Θ → Matrix n K) (h : TailBands H Z) : TailTest H Z :=
  fun B hB => (h B hB).estimate

theorem finite_band_exclusion (hR : Arch R) (hd : 6 ≤ n) (hd' : n ≤ 31)
    (hcoord : Complete H.coord) (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹)
    (hh : HeadTest H (H.turn A.c A.q)) (hw : RestTest H)
    (hdet : DeterminantTest H (H.mixed (H.turn A.c A.q) - 17/10*H.tail))
    (hm : TailBands H (H.turn A.c A.q)) : False :=
  finite_angular_exclusion H A hR hd hd' hcoord hr hh hw hdet (tail_of_bands H _ hm)

end Phase

end
end PPT.Finite

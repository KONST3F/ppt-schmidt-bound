import PPT.Finite.GainMatrix
import PPT.AngularInput

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Gain under an angular test mean

Regularity of the sine, cosine and scalar resolvents supplies the
two variance tests. The two moments follow from the one-sided modes.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics
open Roots (root)
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {n m : Nat}

theorem projection_tests {E : Average Θ K} (A : Angles E) (x z : Θ → K)
    (hx : A.regular x) (hz : A.regular z) :
    ProjectionTests E A.c A.q x z := by
  have hu := A.add (A.mul A.rq hx) (A.mul A.rc hz)
  have hv := A.add (A.mul A.rc hx) (A.mul A.rq hz)
  exact ⟨A.star hu,A.positive (A.toTestMean.sub hu (A.regular_const _)),A.positive hv⟩

variable [Roots R] (H : BalancedInput K R Θ n m) (A : Angles H.E)

theorem projection_regular (hd : 6 ≤ n)
    (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹) :
    ProjectionTests H.E A.c A.q (traceB H) (traceZB H A.c A.q) := by
  have hb : A.toTestMean.MatrixTest H.B :=
    A.toTestMean.product (A.toTestMean.const_matrix (H.Y 0)) (H.angular_test A hd hr)
  exact projection_tests A _ _ (A.toTestMean.trace hb)
    (A.toTestMean.trace (A.toTestMean.product (H.rotated_test A hd hr) hb))

theorem angular_gain (hR : Arch R) (hd : 6 ≤ n)
    (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹) :
    GainTest H (H.turn A.c A.q) := by
  obtain ⟨hfirst,hsecond⟩ := H.angle_moments A hR hd hr
  exact measured_gain H A.c A.q hd A.hc A.hq A.ht hr hfirst hsecond
    (projection_regular H A hd hr)

theorem finite_angular_exclusion (hR : Arch R) (hd : 6 ≤ n) (hd' : n ≤ 31)
    (hcoord : Complete H.coord) (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹)
    (hh : HeadTest H (H.turn A.c A.q)) (hw : RestTest H)
    (hdet : DeterminantTest H (H.mixed (H.turn A.c A.q) - 17/10*H.tail))
    (hm : TailTest H (H.turn A.c A.q)) : False :=
  finite_measured_exclusion H hd hd' hcoord (H.turn A.c A.q)
    (H.canonical_rotation hd A.c A.q A.hc A.hq A.ht hr) (H.angular_costs A hd hr) hh
    (angular_gain H A hR hd hr) hw hdet hm

end Phase

end
end PPT.Finite

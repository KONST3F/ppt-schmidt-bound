import PPT.Finite.CircleChart

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Uniformly separated charts suffice

The finite interval proof calls (15) only for charts that already give
a strict quantitative gap from the imaginary axis. No compactness
argument about an arbitrary noncrossing disk is therefore required.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Geometry
open PPT.Bridge.Exchange
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {n m : Nat}
variable [Roots R]

def UniformSupport (L : Coordinates K R) (D B : Matrix n K)
    (d : Bool → Nat → C R) : Prop :=
  ∀ (a ρ c e Q off : R), 0 < ρ → 0 < Q →
    (∀ r : K, onChart (L.re r) (L.im r) c e Q ρ →
      ∀ z, HasEigenvalue (shifted D B r) z →
        Sector a (outerRadius ρ off) (magnitude (L.re z)) ((L.im z)^2)
          (sqNorm (L.re r) (L.im r))) →
    CauchySupport L D B d c e Q ρ

theorem estimate_of_uniform_support {L : Coordinates K R} {D B : Matrix n K} {q : R}
    (d : Bool → Nat → C R)
    (hp : ∀ M : R, (∀ N : Nat, combined N d ≤ M) → q*(n:R)^2 ≤ M)
    (hs : UniformSupport L D B d) : DiskEstimate L D B q := by
  intro a ρ c e Q off limit ha ha' hr hQ _ _ hl hsec
  have hc := hs a ρ c e Q off hr hQ (fun r hr z hz => (hsec r hr).2 z hz)
  have hρ : 0 < ρ^2 := by rw [Semiring.pow_two]; exact mul_pos hr hr
  rw [show q*((n:R)*ρ)^2 = (q*(n:R)^2)*ρ^2 by grind,← le_div hρ]
  apply hp
  intro N
  rw [le_div hρ]
  exact hc.finite_band ha ha' hr hl hsec rfl N

variable (H : BalancedInput K R Θ n m) (A : Angles H.E)

theorem finite_uniform_exclusion (hR : Arch R) (hd : 6 ≤ n) (hd' : n ≤ 31)
    (hcoord : Complete H.coord) (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹)
    (hh : HeadTest H (H.turn A.c A.q)) (hw : RestTest H)
    (hdet : DeterminantTest H (H.mixed (H.turn A.c A.q) - 17/10*H.tail))
    (hm : ∀ B, Tail H.coord H.Y B → UniformSupport H.coord (H.Y 0) B (matrixModes H B)) : False :=
  finite_angular_exclusion H A hR hd hd' hcoord hr hh hw hdet
    (fun B hB => estimate_of_uniform_support (matrixModes H B)
      (matrix_parseval H A hR hd hr B) (hm B hB))

end Phase

end
end PPT.Finite

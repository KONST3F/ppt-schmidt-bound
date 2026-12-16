import PPT.Finite.ModePrimitive

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Testing one boundary value of a spectral primitive

The relevant Cauchy input is a support inequality. Pair the coefficient
vector with the primitive on the boundary, rotated by the conjugate
unit parameter. Three scalar tests of mean zero may be added before
choosing a boundary point. The loss is then affine in these tests.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Geometry
open Roots (root)
variable {K : Type} [Field K] [Hermitian K] {n : Nat}

def componentLoss (L : Coordinates K R) (r z : K) :=
  Geometry.defect (magnitude (L.re z)) ((L.im z)^2) (sqNorm (L.re r) (L.im r))

def Components (L : Coordinates K R) (D B : Matrix n K) (r : K)
    (z : Fin n → K) (p : Fin n → Nat → C R) : Prop :=
  (∀ i, HasEigenvalue (shifted D B r) (z i)) ∧
  traceSq (shifted D B r) = sigma (fun i => z i*z i) ∧
  ∀ i, Segment (qnorm (magnitude (L.re (z i))) ((L.im (z i))^2))
    (qreal (magnitude (L.re (z i))) ((L.im (z i))^2)) (p i)

def boundaryPair (L : Coordinates K R) (N : Nat) (d : Bool → Nat → C R)
    (z : Fin n → K) (p : Fin n → Nat → C R) :=
  PPT.Analytic.total (List.finRange n) (fun i =>
    aligned N (d (positiveSide (L.re (z i)))) (p i))

def firstTest (L : Coordinates K R) (D B : Matrix n K) (r : K) :=
  Geometry.direction (L.re r) (L.im r) (L.re (center D B)) (L.im (center D B))

def secondTest (L : Coordinates K R) (B : Matrix n K) (r : K) :=
  L.re (traceSq (smul r B))

variable {L : Coordinates K R} {D B : Matrix n K} {r : K}
  {z : Fin n → K} {p : Fin n → Nat → C R} {a U : R} {limit : Option R}

theorem Components.loss (h : Components L D B r z p) :
    PPT.Analytic.total (List.finRange n) (fun i => componentLoss L r (z i)) =
      Phase.loss L (shifted D B r) (1+L.re (sq r)) := by
  have he (i : Fin n) : componentLoss L r (z i) =
      (1+L.re (sq r)) - L.re (z i*z i) := by
    unfold componentLoss Geometry.defect sqNorm
    rw [L.norm,L.second]
    have := (magnitude_laws (L.re (z i))).2.2.2.1
    grind
  simp only [he,PPT.Analytic.total_sub,PPT.Analytic.total_const,List.length_finRange,
    Phase.loss,h.2.1,sigma_total,L.toReadout.total_real]

variable [Roots R]

theorem Components.bound (h : Components L D B r z p)
    (hl : ∀ l, limit = some l → 0 ≤ l)
    (hlim : ∀ l, limit = some l → Phase.loss L (shifted D B r) (1+L.re (sq r)) ≤ l)
    (hs : ∀ x, HasEigenvalue (shifted D B r) x →
      Sector a U (magnitude (L.re x)) ((L.im x)^2) (sqNorm (L.re r) (L.im r)))
    (N : Nat) (d : Bool → Nat → C R) :
    boundaryPair L N d z p ≤ root (combined N d)*slope a U limit*
      (coef a*Phase.loss L (shifted D B r) (1+L.re (sq r)) + (n:R)*(U*L.re (sq r)/16)) := by
  have hi (i : Fin n) := hs _ (h.1 i)
  have hn (i : Fin n) (_ : i ∈ List.finRange n) : 0 ≤ componentLoss L r (z i) :=
    (hi i).base.2.2
  have hx (i : Fin n) (hmem : i ∈ List.finRange n) (l : R) (hh : limit=some l) :
      componentLoss L r (z i) ≤ l := by
    have hc := each_le_total _ hn hmem
    rw [h.loss] at hc
    exact le_trans hc (hlim _ hh)
  have hq := PPT.Analytic.total_mono (List.finRange n)
    (fun i hmem => sector_projection (hi i) hl (hx i hmem) (p i) (h.2.2 i) N d
        (positiveSide (L.re (z i))))
  rw [PPT.Analytic.total_scale,PPT.Analytic.total_add,PPT.Analytic.total_scale,
    PPT.Analytic.total_const,List.length_finRange] at hq
  rw [← h.loss,L.norm]
  exact hq

/-- Boundary support after adding arbitrary multiples of three zero-mean
tests: |r|²−ρ, Re(r tr(DB)) and Re(r² tr(B²)). -/
def CauchySupport (L : Coordinates K R) (D B : Matrix n K)
    (d : Bool → Nat → C R) (c e Q ρ : R) : Prop :=
  ∀ (N : Nat) (x y w : R), ∃ (r : K) (z : Fin n → K) (p : Fin n → Nat → C R),
    onChart (L.re r) (L.im r) c e Q ρ ∧ Components L D B r z p ∧
    ρ*combined N d ≤ root (ρ+sqNorm (c/Q) (e/Q))*
      (boundaryPair L N d z p + x*(L.re (sq r)-ρ) +
       y*firstTest L D B r + w*secondTest L B r)

end Phase

end
end PPT.Finite

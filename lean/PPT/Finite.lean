import PPT.Finite.Certificates
import PPT.Finite.Bridge

/-!
Finite-certificate result.  The arithmetic in the tests is evaluated by
kernel reduction; the separate Python generator is outside the proof.
The bridge rules out the simultaneous unrounded scalar inequalities,
including the two disk families, over an ordered field with nonnegative
square roots. Deriving these hypotheses from matrices is a separate
analytic argument in the article.
-/

namespace PPT.Finite
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem all_sign_cases : census certificates = true := by decide +kernel

/-- Number of initial boxes, total leaves and maximum depth. -/
def statistics (rs : List Row) : Nat × Nat × Nat :=
  (rs.length, rs.foldl (fun s r => s + leaves r.tree.plan) 0,
    rs.foldl (fun h r => max h (depth r.tree.plan)) 0)

theorem certificate_size : statistics certificates = (260, 2359, 25) := by
  decide +kernel

/-- For every admissible dimension and imbalance there is a verified
    bisection tree rooted at the prescribed initial box. -/
theorem checked_plans (d v : Nat) (hd : 6 ≤ d) (hd' : d ≤ 31)
    (hv : v ≤ d) (hp : v % 2 = d % 2) :
    ∃ p : Plan, check d v (initial d v) p = true :=
  census_sound certificates all_sign_cases d v hd hd' hv hp

/-- Every point of the original domain belongs to a descendant box whose
    rational leaf test succeeds.  This includes all subdivision boundaries. -/
theorem finite_cover (d v : Nat) (hd : 6 ≤ d) (hd' : d ≤ 31)
    (hv : v ≤ d) (hp : v % 2 = d % 2)
    (pt : Point) (hpt : Inside pt (initial d v)) :
    Covered d v pt := by
  obtain ⟨p,hp⟩ := checked_plans d v hd hd' hv hp
  exact check_sound p .refl hpt hp

open Lean.Grind Std

/-- No continuous solution of the scalar inequalities survives the
    finite-dimensional branch, in particular over the real field. -/
theorem finite_dimension_exclusion
    {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [Roots R]
    {d v : Nat} (hd : 6 ≤ d) (hd' : d ≤ 31)
    (hv : v ≤ d) (hp : v % 2 = d % 2)
    (o : Obstruction R d v) : False :=
  covered_exclusion hd hp o (finite_cover d v hd hd' hv hp o.data.pt o.data.initial)

end PPT.Finite

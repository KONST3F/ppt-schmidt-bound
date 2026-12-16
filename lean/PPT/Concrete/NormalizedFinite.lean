import PPT.Concrete.HeadMatrix
import PPT.Concrete.NormalizedTail

/-!
# Ordinary-circle finite exclusion

For the normalized concrete pencil, the only premise still supplied by
a separate module is the determinant comparison.
-/
namespace PPT.Concrete

open PPT.Finite.Phase PPT.Inertia

noncomputable section

/-- The outstanding determinant comparison on the concrete normalized
matrix family, independent of the analytic head and tail estimates. -/
def NormalizedPencil.FiniteDeterminantTest {d : Nat} (P : NormalizedPencil d) (hd : 6≤d) : Prop :=
  let H := P.balanced hd
  DeterminantTest H (H.mixed (P.turnNative hd)-17/10*H.tail)

theorem normalized_finite_exclusion {d : Nat} (P : NormalizedPencil d)
    (hd : 6≤d) (hd' : d≤31) (hdet : P.FiniteDeterminantTest hd) : False :=
  finite_complex_head_exclusion (P.balanced hd) ordinaryAngles (P.balanced_coord hd) hd
    (fun _ _=>rfl) hd' (P.normalized_tail hd) hdet

end
end PPT.Concrete

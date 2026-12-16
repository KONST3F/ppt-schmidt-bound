import PPT.Five.Assembly
import PPT.Five.Coverage

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (Roots)
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Roots R]

/-- Certified exclusion given the listed dimension-five spectral witness. -/
theorem exclusion_odd_signs {v : Nat} (s : Controls R v) (hp : v % 2 = 1)
    (hOne : ∀ hv : v = 1, SpectralWitness5 (hv ▸ s)) : False :=
  exclusion_odd_signs_of_cover (finite_five_cover (.inl rfl)) s hp hOne

#print axioms exclusion_odd_signs
end PPT.Five

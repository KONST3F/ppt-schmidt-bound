import PPT.Basis
import PPT.PencilInterface

/-!
Verification contract, not the main theorem. Every named hypothesis in
this file is a proof obligation of the full complex-state theorem.
-/

namespace PPT.EndToEnd
open Lean.Grind
variable {K : Type} [Field K] [Hermitian K]

/-- Homogeneous form: no trace-one restriction is needed. -/
def Goal (K : Type) [Field K] [Hermitian K] (d : Nat) : Prop :=
  ∀ M : State (Fin d) (Fin d) K, IsPPT M → SchmidtLE (d-1) M

/-- The actual rectangular Horodecki criterion, not merely its square consequence. -/
def LowRect (K : Type) [Field K] [Hermitian K] (n : Nat) : Prop :=
  ∀ M : State Bool (Fin n) K, IsPPT M → Separable M

def FullGoal (K : Type) [Field K] [Hermitian K] : Prop :=
  ∀ d : Nat, 2 ≤ d → Goal K d

theorem two_from_rect (h : LowRect K 2) : Goal K 2 := by
  intro M hp
  exact two_of_low hp h

theorem three_from_rect (h : LowRect K 3) : Goal K 3 := by
  intro M hp
  exact three_of_low hp h

/-- Exactly the six dimension regions of the paper. These are propositions
to prove, not imports or axioms. -/
structure Regions (K : Type) [Field K] [Hermitian K] : Prop where
  two : Goal K 2
  three : Goal K 3
  four : Goal K 4
  five : Goal K 5
  finite : ∀ d : Nat, 6 ≤ d → d ≤ 31 → Goal K d
  large : ∀ d : Nat, 32 ≤ d → Goal K d

theorem assemble_regions (H : Regions K) : FullGoal K := by
  intro d hd
  by_cases hlarge : 32 ≤ d
  · exact H.large d hlarge
  by_cases hm : 6 ≤ d
  · exact H.finite d hm (by omega)
  have h : d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact H.two
  · exact H.three
  · exact H.four
  · exact H.five

theorem coverage_iff : Regions K ↔ FullGoal K := by
  constructor
  · exact assemble_regions
  · intro h
    exact ⟨h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),
      fun d hd _ => h d (by omega),fun d hd => h d (by omega)⟩

end PPT.EndToEnd


import PPT.Five.DeterminantTransfer
import PPT.Five.FirstTransfer

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (Box Point Inside Descends Roots)
open PPT.Finite.Roots
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Roots R]

/-- Exactly the residual analytic data for odd sign imbalance one. No
    theorem from quantum information or complex analysis is asserted here. -/
structure SpectralWitness5 (s : Controls R 1) : Prop where
  data : ∃ z r W C : R, HeadWitness (weight5 s.β) s.δ z ∧
    DetWitness5 s z r ∧ FirstWitness5 s z W C

/-- Kernel-checked symbolic transfer independent of the list of boxes. -/
theorem exclusion_one_of_cover (hcov : ∀ pt : Point, Inside pt rootBox →
      ∃ b r, Descends rootBox b ∧ Inside pt b ∧ accepts 1 b r = true)
    (s : Controls R 1) (hs : SpectralWitness5 s) : False := by
  obtain ⟨z,r,W,C,hh,hD,hF⟩ := hs.data
  obtain ⟨b,rule,hb,hi,hpass⟩ := hcov s.pt s.initial
  have hl : Local s b := ⟨outer hb,hi⟩
  cases rule
  next =>
    rw [hl.not_empty] at hpass
    cases hpass
  next => exact hl.reject_det5 hh hD hpass
  next i => exact hl.first_reject5 hh hF hpass

theorem exclusion_large_imbalance {v : Nat} (s : Controls R v) (hv : 3 ≤ v) : False := by
  have H := natCast_le_natCast_of_le (R:=R) 3 v hv
  have h3 : ((3:Nat):R)=3 := by
    have H3 := PPT.Finite.ev_nat (R:=R) 3
    rw [Rat.natCast_ofNat, PPT.Finite.ev_lit 3] at H3
    exact H3.symm
  rw [h3] at H
  exact large_v_no s.β s.δ s.x s.t s.beta.1 s.beta.2 s.delta.1 s.delta.2
    (by have := s.signs.1; grind) s.traceLower s.traceUpper

theorem exclusion_odd_signs_of_cover (hcov : ∀ pt : Point, Inside pt rootBox →
      ∃ b r, Descends rootBox b ∧ Inside pt b ∧ accepts 1 b r = true)
    {v : Nat} (s : Controls R v) (hp : v%2=1)
    (hOne : ∀ hv : v=1, SpectralWitness5 (hv ▸ s)) : False := by
  by_cases he : v=1
  · subst v
    exact exclusion_one_of_cover hcov s (hOne rfl)
  · exact exclusion_large_imbalance s (by omega)

#print axioms exclusion_one_of_cover
#print axioms exclusion_large_imbalance
#print axioms exclusion_odd_signs_of_cover
end
end PPT.Five


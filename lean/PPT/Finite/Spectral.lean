import PPT.Finite.SpectralPressure
import PPT.Finite

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open PPT.Analytic Roots
variable [Roots R]
variable {d v : Nat} {I : Type w} {L : List I} {z y ε : I → R}

/-- The mixed estimates, expressed as bounds on twice the normalized
mixed energy βC rather than on the remaining pressure. In particular,
the hypotheses do not contain the pressure inequality (7). -/
def MixedEstimates (d v : Nat) (β δ x m C : R) : Prop :=
  let D := (d:R)
  let t := root (1-δ)
  let r := mixedRadius D (m*m-x*x) δ
  let T := tailT D β (m*m-x*x)
  let E := 2*β*C
  E ≤ 2*β*price d (majorJ D r (moment (1-δ) t) δ m (root t)) ∧
  (∀ a ρ : R, 0 < a → a ≤ 7/10 → 0 < ρ → 2*D*ρ+δ ≤ 1-a*a →
    E*(D*ρ)^2 ≤ diskCost D δ β a ρ
      (root (majorK D δ)/(2*D)) (weighted d β δ m/(4*D*D)) (some (1-a*a))) ∧
  (d = 6 → v = 0 →
    ∀ a k Q ρ : R, 0 < a → a ≤ 7/10 → 0 < k → 0 < Q → 0 < ρ →
      threshold D k T ≤ Q → ρ*Q ≤ margin a k δ x →
      let off := (root (majorK D δ)+(1+k)*x*T)/Q
      E*(D*ρ)^2 ≤ diskCost D δ β a ρ off (β*off*off) none)

/-- From (2), normalized trace and disk data, the two real spectral
inputs and the analytic energy bounds to exclusion in dimensions 6–31. -/
theorem finite_weighted_exclusion {β δ μ x r C : R} (hd : 6 ≤ d) (hd' : d ≤ 31)
    (hv : v ≤ d) (hpar : v%2 = d%2)
    (hδ : δ ≤ (d:R)) (hx : 0 ≤ x) (hμ : x ≤ μ*d)
    (hp : WeightedPencil (1/(d:R)) (ratio (d:R)) β (1-δ) μ)
    (hL : DiskData (1/(d:R)) (1-δ) r L z y) (he : SignData v x L ε z)
    (hS : SpectralPressure d v β δ C)
    (hc : MixedEstimates d v β δ x (traceBudget (d:R) β δ) C) : False := by
  obtain ⟨s,hb,hs,hx',hm⟩ := controls_of_spectrum hd hδ hx hμ hp hL he
  have hp' : SpectralPressure d v s.β s.δ C := by rw [hb,hs]; exact hS
  have hc' : MixedEstimates d v s.β s.δ s.x s.m C := by rw [hb,hs,hx',hm]; exact hc
  obtain ⟨hdet,hfirst,hsecond⟩ := hc'
  have hr := spectral_room s hd hp'
  refine finite_dimension_exclusion hd hd' hv hpar ⟨s,le_trans hr hdet,?_,?_⟩
  · intro a ρ ha ha1 hρ hc
    exact le_trans (mul_le_mul_of_nonneg_right hr sq_nonneg) (hfirst a ρ ha ha1 hρ hc)
  · intro hd6 hv0 a k Q ρ ha ha1 hk hQ hρ hth hmr
    exact le_trans (mul_le_mul_of_nonneg_right hr sq_nonneg)
      (hsecond hd6 hv0 a k Q ρ ha ha1 hk hQ hρ hth hmr)

/-- Variant with lists of eigenvalues supplying the first inertia estimate.
The energy estimates still include the analytical input of the manuscript. -/
theorem finite_spectral_exclusion {β δ μ x r C : R} (hd : 6 ≤ d) (hd' : d ≤ 31)
    (hv : v ≤ d) (hpar : v%2 = d%2)
    (hδ : δ ≤ (d:R)) (hx : 0 ≤ x) (hμ : x ≤ μ*d)
    (hp : PencilData d (1/(d:R)) (ratio (d:R)) β (1-δ) μ)
    (hL : DiskData (1/(d:R)) (1-δ) r L z y) (he : SignData v x L ε z)
    (hS : SpectralPressure d v β δ C)
    (hc : MixedEstimates d v β δ x (traceBudget (d:R) β δ) C) : False := by
  obtain ⟨hξ,_,_,hp0,_⟩ := reciprocal (six (R := R) hd)
  exact finite_weighted_exclusion hd hd' hv hpar hδ hx hμ
    (weighted_of_spectrum hξ (by grind) hp) hL he hS hc

end
end PPT.Finite

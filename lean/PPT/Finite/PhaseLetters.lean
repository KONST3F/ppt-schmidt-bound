import PPT.Finite.PhaseTail
import PPT.Finite.DiskAggregation

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Passing the trace-balanced family to the second chart

The aggregate hypotheses concern the *original* weights and observations.
The pointwise hypotheses concern arbitrary unit coefficient vectors;
only the analytic estimate needs the restricted trace range.
-/
namespace Phase
open PPT.Analytic Roots Geometry

variable {I : Type v} {J : Type w} {L : List I} {w : I → R} {t c : I → C R}
variable {β x z δ m H : R} {d v : Nat}
variable [Roots R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem total_index (S : List I) (f : I → R) :
    total (List.finRange S.length) (fun j => f (S.get j)) = total S f := by
  have he : (List.finRange S.length).map S.get = S := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp
  rw [← total_map,he]

/-- Supply the second chart without any choice-of-basis hypothesis:
the trace budget, the cap on unit combinations from the spectral test,
and individual bounds for admissible unit combinations suffice. -/
theorem second_letters (F : List J) (p : J → R) (b : J → Bool)
    (f g : J → I → C R)
    (hz : z^2=x^2) (hw : ∀ i ∈ L, 0 ≤ w i) (hs : total L w ≤ β)
    (hH : β*H ≤ total L (fun i => w i*energy F p b f g i))
    (ht : total L (fun i => w i*norm (t i)) ≤ (1-β)*(m*m-x*x))
    (hd : ∀ a, unitVector L a → norm (observation L a t) ≤ (d:R)^2)
    (hc : ∀ a, unitVector L a → norm (observation L a c) ≤ majorK (d:R) δ)
    (hchart :
      let D := (d:R)
      let T := tailT D β (m*m-x*x)
      d=6 → v=0 →
      ∀ a k Q ρ : R, 0 < a → a ≤ 7/10 → 0 < k → 0 < Q → 0 < ρ →
        threshold D k T ≤ Q → ρ*Q ≤ margin a k δ x →
        ∀ r, unitVector L r → norm (observation L r t) ≤ T^2 →
          let cr := observation L r c
          let tr := observation L r t
          energyAt L F p b f g r*(D*ρ)^2 ≤
            diskFactor D δ a ρ ((root (majorK D δ)+(1+k)*x*T)/Q) none *
              (ρ+sqNorm ((cr.re-(1+k)*z*tr.re)/Q) ((cr.im-(1+k)*z*tr.im)/Q))) :
    SecondLetters d v β δ x m H := by
  intro hd6 hv
  obtain ⟨S,u,hu,hm,hA,hM⟩ := balanced_tail hw hs ht hd
  refine ⟨Fin S.length,List.finRange S.length,fun _ => u,
      fun i => (observation L (S.get i) c).re,fun i => (observation L (S.get i) c).im,
      fun i => (observation L (S.get i) t).re,fun i => (observation L (S.get i) t).im,
      fun i => energyAt L F p b f g (S.get i),z,hz,fun _ _ => hu,?_,?_,?_,?_,?_⟩
  · exact (total_index S (fun _ => u)).trans hm
  · have he := total_index S (fun a => u*energyAt L F p b f g a)
    rw [hM.energy_sum F p b f g] at he
    rw [he]
    exact hH
  · exact fun i _ => hc (S.get i) (hA _ (S.get_mem i)).1
  · exact fun i _ => (hA _ (S.get_mem i)).2
  · intro a k Q ρ ha ha' hk hQ hρ hth hmr i _
    obtain ⟨hun,htr⟩ := hA _ (S.get_mem i)
    exact hchart hd6 hv a k Q ρ ha ha' hk hQ hρ hth hmr _ hun htr

end Phase

end
end PPT.Finite

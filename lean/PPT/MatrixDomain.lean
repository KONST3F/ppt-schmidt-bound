import PPT.DiskReadout
import PPT.Finite.SpectralDomain

/-!
# From a normalized matrix pencil to the scalar control region

An ordinary PPT density and the eigenvalue-disk test on the pencil
supply the scalar domain of the finite exclusion. Only the ordering and
normalization of the weights, the choice of phase, and the scalar
coordinate and eigenvalue hypotheses are additional inputs. The
mixed-energy bounds and averaged pressure are separate obligations.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [PPT.Finite.Roots R]
variable {n m : Nat}


/-- Control data with the index computed for a prescribed eigenvalue
list satisfying the two trace identities. This variant allows the list
to be the one used in a diagonal presentation of the resolvent. -/
theorem controls_of_moments (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0)))
    (z : Fin n → K) (hz : ∀ j, HasEigenvalue (Y 0) (z j))
    (htr : tr (Frame.fin n) (Y 0) = sigma z)
    (hsq : traceSq (Y 0) = sigma (fun j => z j * z j)) :
    ∃ v : Nat,
      v ≤ n ∧ v%2 = n%2 ∧
      SignedData v (realTrace L (Y 0)) (List.finRange n)
        (fun j => direction (L.re (z j))) (fun j => magnitude (L.re (z j))) ∧
      ∃ s : PPT.Finite.Controls R n v,
        s.β = 1 - weight L.toReadout a 0 ∧ s.δ = defect L (Y 0) ∧
        s.x = realTrace L (Y 0) ∧ s.m = PPT.Finite.traceBudget (n:R) s.β s.δ := by
  let β := 1 - weight L.toReadout a 0
  let ξ := 1 / (n:R)
  have hD := PPT.Finite.six (R := R) hd
  obtain ⟨hx,hξ,_,hc,_⟩ := PPT.Finite.reciprocal hD
  have hr : PPT.Finite.ratio (n:R)*((n:R)+1) = (n:R)-1 :=
    Field.div_mul_cancel (show (n:R)+1 ≠ 0 by grind)
  have h₀ : weight L.toReadout a 0 = 1-β := by unfold β; grind
  have hb : PPT.Analytic.total ((List.finRange m).map Fin.succ) (weight L.toReadout a) = β := by
    rw [List.finRange_succ,PPT.Analytic.total_cons] at hs
    grind
  have ht := PPT.Finite.Roots.sq (ξ^2 * L.re (sq (tr (Frame.fin n) (Y 0))))
    (mul_nonneg sq_nonneg (L.pos _ (Hermitian.cone_norm _)))
  have hp : PPT.Finite.WeightedPencil ξ (PPT.Finite.ratio (n:R)) β (1-defect L (Y 0))
      (PPT.Finite.Roots.root (ξ^2 * L.re (sq (tr (Frame.fin n) (Y 0))))) :=
    leading_estimates L.toReadout alg a Y ppt disk hx hξ hr (by grind) ht hw h₀ hb
      (leading_entry L _ hphase hx)
  obtain ⟨v,hv,hpar,hL,hε⟩ := signed_disk_given L Y disk 0 hx z hz htr hsq
  obtain ⟨hpos,hμ⟩ := real_trace_bound L (Y 0) hx (PPT.Finite.Roots.nn _) ht
  have hδ : defect L (Y 0) ≤ (n:R) := by unfold defect; grind
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := PPT.Finite.controls_of_spectrum hd hδ hpos hμ hp hL
    (show PPT.Finite.SignData v (realTrace L (Y 0)) (List.finRange n)
      (fun j => direction (L.re (z j))) (fun j => magnitude (L.re (z j))) from hε)
  exact ⟨v,hv,hpar,hε,s,h₁,h₂,h₃,by rw [h₁,h₂]; exact h₄⟩

/-- The β, δ, x and m of the scalar control region are fixed by the
actual pencil. The imbalance v is accompanied by its signed spectrum. -/
theorem controls_of_matrices (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0))) :
    ∃ (z : Fin n → K) (v : Nat), (∀ j, HasEigenvalue (Y 0) (z j)) ∧
      v ≤ n ∧ v%2 = n%2 ∧
      SignedData v (realTrace L (Y 0)) (List.finRange n)
        (fun j => direction (L.re (z j))) (fun j => magnitude (L.re (z j))) ∧
      ∃ s : PPT.Finite.Controls R n v,
        s.β = 1 - weight L.toReadout a 0 ∧ s.δ = defect L (Y 0) ∧
        s.x = realTrace L (Y 0) ∧ s.m = PPT.Finite.traceBudget (n:R) s.β s.δ := by
  obtain ⟨z,hz,ht,hsq⟩ := spectral_moments alg (Y 0)
  obtain ⟨v,hv,hpar,hε,rest⟩ := controls_of_moments L alg a Y ppt disk hd hw hs hphase hreal
    z hz ht hsq
  exact ⟨z,v,hz,hv,hpar,hε,rest⟩

end
end PPT.Inertia


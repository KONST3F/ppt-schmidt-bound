import PPT.Finite.PhaseTrace

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Recovering the entire trace budget

The first pencil inequality controls all weighted squared traces, not
only the leading trace. This supplies the remaining aggregate input
for trace balancing and the trace part of the odd-dimensional chart.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace

variable {K : Type} [Field K] [Hermitian K] {n m : Nat}

theorem scaled_trace_energy (L : Coordinates K R)
    (a : Fin m → K) (Y : Fin m → Matrix n K)
    (ppt : IsPPT (density (Frame.fin m).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    {c ξ : R} (hr : c*((n:R)+1)=(n:R)-1) (hx : (n:R)*ξ=1) :
    (n:R)^2*c + 2*c*PPT.Analytic.total (List.finRange m)
        (fun i => PPT.Inertia.weight L.toReadout a i * norm (traceValue L Y i)) ≤
      (n:R)^2 * PPT.Analytic.energy (List.finRange m) (PPT.Inertia.weight L.toReadout a)
        (PPT.Inertia.rows L.toReadout ξ Y) := by
  let X := fun k => smul (a k) (Y k)
  have he := real_pencil_bound L.toReadout X ppt hr
  have ht (i : Fin m) : L.re (sq (tr (Frame.fin n) (X i))) =
      PPT.Inertia.weight L.toReadout a i * norm (traceValue L Y i) := by
    unfold X PPT.Inertia.weight traceValue norm
    rw [tr_smul,L.toReadout.sq_product,L.norm (tr (Frame.fin n) (Y i))]
  simp only [ht] at he
  rw [scaled_energy]
  let S := PPT.Analytic.total (List.finRange m) (fun i =>
       PPT.Analytic.total (List.finRange m) (fun j => L.re (sq (traceRow X i j))))
  have h : (n:R)^2 * (ξ^2*S) = S := by
    have := congrArg (fun z => z^2*S) hx
    grind
  unfold S X at h
  rw [h]
  unfold X at he
  grind

theorem upper_energy (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) (disk : DiskTest Y)
    {ξ c β : R} (hx : (n:R)*ξ = 1) (hp : 0 < ξ)
    (hphase : L.im (traceSq (Y 0))=0)
    (h₀ : PPT.Inertia.weight L.toReadout a 0=1-β)
    (hβ : PPT.Analytic.total ((List.finRange m).map Fin.succ) (PPT.Inertia.weight L.toReadout a) = β) :
    PPT.Analytic.energy (List.finRange (m+1)) (PPT.Inertia.weight L.toReadout a) (PPT.Inertia.rows L.toReadout ξ Y)
      ≤ c + surplus ξ c β (1-defect L (Y 0)) := by
  have hu := normalized_rows L.toReadout alg Y disk hx hp
  rw [List.finRange_succ] at hu ⊢
  have he := energy_refined 0 _ (PPT.Inertia.weight L.toReadout a) _ hu (fun i _ =>
    L.pos _ (Hermitian.cone_norm _))
  have h : PPT.Inertia.rows L.toReadout ξ Y 0 0 = (1-ξ+(1-defect L (Y 0))*ξ)^2 :=
    leading_entry L (Y 0) hphase hx
  rw [h₀,hβ,h] at he
  unfold surplus
  grind


variable [Roots R]
open Roots

theorem scalar_trace_budget {D β δ S H : R} (hD : 6 ≤ D)
    (hb : β < 1) (hs : 0 ≤ S)
    (hlo : D^2*ratio D + 2*ratio D*S ≤ D^2*H)
    (hhi : H ≤ ratio D + surplus (1/D) (ratio D) β (1-δ)) :
    S ≤ (1-β)*(traceBudget D β δ)^2 := by
  obtain ⟨_,_,_,hc,_⟩ := reciprocal hD
  rw [surplus_eq] at hhi
  have hh := mul_le_mul_of_nonneg_left hhi (sq_nonneg (a := D))
  have hboth : 2*ratio D*S ≤ surplusAt (ratio D) β (δ/D)*D*D := by grind
  have h2 : 0 < 2*ratio D := by grind
  have hp := mul_pos h2 (show 0 < 1-β by grind)
  have he := le_trans (mul_nonneg (show 0 ≤ 2*ratio D by grind) hs) hboth
  have ht := sq _ (nn_div he hp)
  unfold traceBudget
  rw [ht]
  apply (mul_le_mul_iff_of_pos_left h2).mp
  have := Field.div_mul_cancel (x := surplusAt (ratio D) β (δ/D)*D*D)
      (show 2*ratio D*(1-β) ≠ 0 by grind)
  grind

/-- Full inequality (3), including all tail traces, from the PPT pencil. -/
theorem full_trace_budget (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hphase : L.im (traceSq (Y 0))=0)
    {β : R} (hb : β < 1) (h₀ : PPT.Inertia.weight L.toReadout a 0=1-β)
    (hβ : PPT.Analytic.total ((List.finRange m).map Fin.succ)
      (PPT.Inertia.weight L.toReadout a) = β) :
    PPT.Analytic.total (List.finRange (m+1))
        (fun i => PPT.Inertia.weight L.toReadout a i * norm (traceValue L Y i)) ≤
      (1-β)*(traceBudget (n:R) β (defect L (Y 0)))^2 := by
  have hD := PPT.Finite.six (R := R) hd
  obtain ⟨hx,hp,_,_,_⟩ := reciprocal hD
  have hr : ratio (n:R)*((n:R)+1)=(n:R)-1 :=
    Field.div_mul_cancel (show (n:R)+1 ≠ 0 by grind)
  exact scalar_trace_budget hD hb
    (total_nn _ (fun i _ => mul_nonneg (L.pos _ (Hermitian.cone_norm _)) (norm_nn _)))
    (scaled_trace_energy L a Y ppt hr hx)
    (upper_energy L alg a Y disk hx hp hphase h₀ hβ)

theorem tail_budget (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hphase : L.im (traceSq (Y 0))=0)
    {β : R} (hb : β < 1) (h₀ : PPT.Inertia.weight L.toReadout a 0=1-β)
    (hβ : PPT.Analytic.total ((List.finRange m).map Fin.succ)
      (PPT.Inertia.weight L.toReadout a) = β) :
    let M := traceBudget (n:R) β (defect L (Y 0))
    let x := realTrace L (Y 0)
    PPT.Analytic.total ((List.finRange m).map Fin.succ)
        (fun i => PPT.Inertia.weight L.toReadout a i * norm (traceValue L Y i)) ≤
      (1-β)*(M*M-x*x) := by
  have he := full_trace_budget L alg a Y ppt disk hd hphase hb h₀ hβ
  rw [List.finRange_succ,PPT.Analytic.total_cons,h₀] at he
  have hx : (realTrace L (Y 0))^2 ≤ norm (traceValue L Y 0) := by
    unfold realTrace
    rw [(magnitude_laws _).2.2.2.1]
    simp only [norm,traceValue]
    have := sq_nonneg (a := L.im (tr (Frame.fin n) (Y 0)))
    grind
  have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-β by grind)
  dsimp only
  grind

end Phase

end
end PPT.Finite

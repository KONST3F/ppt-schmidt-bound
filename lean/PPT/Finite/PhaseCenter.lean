import PPT.Finite.PhasePencil

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Uniform bound on the center functional

The leading row of the trace form controls the displacement
for every normalized combination; remove the leading diagonal entry
before applying the scalar observation bound.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
variable {K : Type} [Field K] [Hermitian K] {n m : Nat}

def centerValue (L : Coordinates K R) (Y : Fin (m+1) → Matrix n K)
    (i : Fin (m+1)) : C R :=
  ⟨L.re (traceRow Y 0 i),L.im (traceRow Y 0 i)⟩

theorem center_energy (L : Coordinates K R) (alg : EigenvalueExists K)
    (Y : Fin (m+1) → Matrix n K) (disk : DiskTest Y) (hd : 6 ≤ n) :
    PPT.Analytic.total ((List.finRange m).map Fin.succ)
      (fun i => norm (centerValue L Y i)) ≤ majorK (n:R) (defect L (Y 0)) := by
  let ξ := 1/(n:R)
  obtain ⟨hx,hp,_,_,_⟩ := reciprocal (PPT.Finite.six (R := R) hd)
  have he := (normalized_rows L.toReadout alg Y disk hx hp).contract 0 (List.mem_finRange _)
  have heq (i : Fin (m+1)) :
      PPT.Inertia.rows L.toReadout ξ Y 0 i = ξ^2 * norm (centerValue L Y i) := by
    unfold PPT.Inertia.rows
    rw [L.norm]
    rfl
  change PPT.Analytic.total (List.finRange (m+1)) (PPT.Inertia.rows L.toReadout ξ Y 0) ≤ 1 at he
  have hh : PPT.Analytic.total (List.finRange (m+1)) (fun i => norm (centerValue L Y i)) ≤ (n:R)^2 := by
    have eq : PPT.Inertia.rows L.toReadout ξ Y 0 = fun i => ξ^2 * norm (centerValue L Y i) :=
      funext heq
    rw [eq,PPT.Analytic.total_scale] at he
    have hm : ξ^2 * (n:R)^2 = 1 := by unfold ξ; have := congrArg (fun z => z^2) hx; grind
    apply (mul_le_mul_iff_of_pos_left (show 0 < ξ^2 from sq_pos (by unfold ξ; grind))).mp
    rw [hm]
    exact he
  rw [List.finRange_succ,PPT.Analytic.total_cons] at hh
  have h0 : L.re (traceSq (Y 0))^2 ≤ norm (centerValue L Y 0) := by
    have := sq_nonneg (a := L.im (traceSq (Y 0)))
    simp only [norm,centerValue,traceRow,traceSq] at *
    grind
  unfold majorK defect
  grind

theorem unit_center_cap (L : Coordinates K R) (alg : EigenvalueExists K)
    (Y : Fin (m+1) → Matrix n K) (disk : DiskTest Y) (hd : 6 ≤ n) :
    let tail := (List.finRange m).map Fin.succ
    ∀ a, unitVector tail a →
      norm (observation tail a (centerValue L Y)) ≤ majorK (n:R) (defect L (Y 0)) := by
  dsimp only
  intro a ha
  exact le_trans (observation_bound _ (centerValue L Y) _ ha) (center_energy L alg Y disk hd)

theorem each_center_cap (L : Coordinates K R) (alg : EigenvalueExists K)
    (Y : Fin (m+1) → Matrix n K) (disk : DiskTest Y) (hd : 6 ≤ n) :
    ∀ i ∈ (List.finRange m).map Fin.succ,
      norm (centerValue L Y i) ≤ majorK (n:R) (defect L (Y 0)) := by
  intro i hi
  exact le_trans (each_le_total _ (f := fun j => norm (centerValue L Y j))
    (fun j _ => norm_nn _) hi) (center_energy L alg Y disk hd)

end Phase

end
end PPT.Finite

import PPT.Finite.PhaseLetters
import PPT.DiskReadout

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Trace cap from the disk test

The conjugate trace vector is an admissible pencil coefficient vector.
Testing it once controls the sum of all squared traces. A scalar
completion of squares then applies to any unit vector of coefficients,
including the zero-column padding of the balanced phase construction.
-/
namespace Phase
open PPT.Analytic

variable {I : Type v}

theorem scalar_square (a f z : C R) :
    2*pair false (times a f) z ≤ norm f + norm a * norm z := by
  have := sq_nonneg (a := f.re - (a.re*z.re+a.im*z.im))
  have := sq_nonneg (a := f.im - (a.re*z.im-a.im*z.re))
  simp only [pair,times,norm]
  grind

theorem scalar_sum (L : List I) (a : List (C R)) (f : I → C R) (z : C R)
    (h : a.length = L.length) :
    2*pair false (eval L a f) z ≤ PPT.Analytic.total L (fun i => norm (f i)) + PPT.Analytic.total a norm * norm z := by
  induction L generalizing a with
  | nil =>
    cases a with
    | nil => simp only [eval,pair,zero,total_nil]; grind
    | cons => contradiction
  | cons i L ih =>
    cases a with
    | nil => contradiction
    | cons p a =>
      have hh := ih a (by simp only [List.length_cons,Nat.succ.injEq] at h; exact h)
      have := scalar_square p (f i) z
      have ha (u v : C R) : pair false (plus u v) z = pair false u z + pair false v z := by
        simp only [pair,plus]
        grind
      rw [eval,ha,total_cons,total_cons]
      grind

theorem observation_bound (L : List I) (t : I → C R) (a : List (C R))
    (h : unitVector L a) :
    norm (observation L a t) ≤ PPT.Analytic.total L (fun i => norm (t i)) := by
  have hh := scalar_sum (padded L) a (padFun t) (observation L a t) h.1
  unfold observation at *
  rw [norm_pair,h.2,padded,total_cons,total_map] at hh
  have hz : norm (zero : C R) = 0 := by unfold norm zero; dsimp; grind
  simp only [padFun,hz] at hh
  unfold padded
  grind

open PPT.Inertia PPT.Singular
variable {K : Type} [Field K] [Hermitian K] {n m : Nat}

def traceValue (L : Coordinates K R) (Y : Fin m → Matrix n K) (i : Fin m) : C R :=
  ⟨L.re (PPT.Trace.tr (Frame.fin n) (Y i)),
   L.im (PPT.Trace.tr (Frame.fin n) (Y i))⟩

omit [Hermitian K] in
theorem trace_combination (Y : Fin m → Matrix n K) (v : Fin m → K) :
    PPT.Trace.tr (Frame.fin n) (combination (List.finRange m) Y v) =
      PPT.total (List.finRange m) (fun i => v i * PPT.Trace.tr (Frame.fin n) (Y i)) := by
  unfold combination
  rw [PPT.Trace.tr_terms]
  apply congrArg (PPT.total _)
  funext i
  exact tr_smul _ _ _


theorem trace_energy (L : Coordinates K R) (alg : EigenvalueExists K)
    (Y : Fin m → Matrix n K) (disk : DiskTest Y) :
    PPT.Analytic.total (List.finRange m) (fun i => norm (traceValue L Y i)) ≤ (n:R)^2 := by
  let s := List.finRange m
  let f := fun i => PPT.Trace.tr (Frame.fin n) (Y i)
  let A := combination s Y (conjugate f)
  let r := L.re (normSq s f)
  have he : PPT.Trace.tr (Frame.fin n) A = normSq s f := by
    unfold A s
    rw [trace_combination]
    apply congrArg (PPT.total _)
    funext i
    unfold conjugate f PPT.Trace.sq
    grind
  have hr : r = PPT.Analytic.total s (fun i => norm (traceValue L Y i)) := by
    unfold r normSq
    rw [L.toReadout.total_real]
    simp only [L.norm,norm,traceValue,f]
  obtain ⟨z,hz,ht,_⟩ := spectral_moments alg A
  have hr' : r = PPT.Analytic.total (List.finRange n) (fun j => L.re (z j)) := by
    unfold r
    rw [← he,ht,sigma_total,L.toReadout.total_real]
  have hb (j : Fin n) : (L.re (z j))^2 ≤ r := by
    have hh := L.pos _ (disk (conjugate f) _ (hz j))
    rw [normSq_conjugate,L.toReadout.sub,L.norm] at hh
    have := sq_nonneg (a := L.im (z j))
    unfold r s
    grind
  have hs := total_mono (List.finRange n) (f := fun j => (L.re (z j))^2)
      (g := fun _ => r) (fun j _ => hb j)
  rw [PPT.Analytic.total_const,List.length_finRange] at hs
  have hu := mul_le_mul_of_nonneg_left hs (natCast_nonneg (R := R) (a := n))
  have hl := sum_squared (List.finRange n) (fun j => L.re (z j))
  rw [List.length_finRange,← hr'] at hl
  change PPT.Analytic.total s (fun i => norm (traceValue L Y i)) ≤ (n:R)^2
  rw [← hr]
  by_cases hp : 0 < r
  · apply (mul_le_mul_iff_of_pos_right hp).mp
    grind
  · have := sq_nonneg (a := (n:R))
    grind

theorem unit_trace_cap (L : Coordinates K R) (alg : EigenvalueExists K)
    (Y : Fin (m+1) → Matrix n K) (disk : DiskTest Y) :
    let tail := (List.finRange m).map Fin.succ
    ∀ a, unitVector tail a → norm (observation tail a (traceValue L Y)) ≤ (n:R)^2 := by
  dsimp only
  intro a ha
  have h := trace_energy L alg Y disk
  rw [List.finRange_succ,PPT.Analytic.total_cons] at h
  have := norm_nn (traceValue L Y 0)
  exact le_trans (observation_bound _ (traceValue L Y) _ ha) (by grind)

end Phase

end
end PPT.Finite

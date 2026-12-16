import PPT.Finite.PhaseBalance
import PPT.Finite.SecondDisk

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Tail trace bound and signed energies

The balanced samples satisfy (19) as soon as the tail trace budget
and the trace bound on unit coefficient vectors are supplied. Energy
is represented as any finite signed linear combination of mixed moments.
-/
namespace Phase
open PPT.Analytic Roots
variable {I : Type v} {J : Type w} {L : List I} {w : I → R} {t : I → C R}
variable {β D E : R}

def observation (L : List I) (a : List (C R)) (f : I → C R) : C R :=
  eval (padded L) a (padFun f)

def unitVector (L : List I) (a : List (C R)) : Prop :=
  a.length=(padded L).length ∧ total a norm=1

/-- A signed list of real or imaginary mixed second moments. -/
def energy (F : List J) (c : J → R) (b : J → Bool)
    (f g : J → I → C R) (i : I) :=
  total F (fun j => c j * pair (b j) (f j i) (g j i))

def energyAt (L : List I) (F : List J) (c : J → R) (b : J → Bool)
    (f g : J → I → C R) (a : List (C R)) :=
  total F (fun j => c j * pair (b j) (observation L a (f j)) (observation L a (g j)))

def Mixed (L : List I) (w : I → R) (S : List (List (C R))) (u : R) : Prop :=
  ∀ (f g : I → C R) (b : Bool),
    total S (fun a => u*pair b (observation L a f) (observation L a g)) =
    total L (fun i => w i*pair b (f i) (g i))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_linear {K : Type l} (A : List K) (z p q : K → R) (r : R) :
    total A (fun x => z x*(r*p x+q x)) =
    r*total A (fun x => z x*p x)+total A (fun x => z x*q x) := by
  simp only [Semiring.left_distrib,total_add]
  have h' : (fun x => z x*(r*p x)) = (fun x => r*(z x*p x)) := by
    funext x; grind
  rw [h',total_scale]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Mixed.energy_sum {S : List (List (C R))} {u : R} (h : Mixed L w S u)
    (F : List J) (c : J → R) (b : J → Bool) (f g : J → I → C R) :
    total S (fun a => u*energyAt L F c b f g a) =
      total L (fun i => w i*energy F c b f g i) := by
  induction F with
  | nil => simp only [energyAt,energy,total_nil,total_scale_right]; grind
  | cons j F ih =>
    unfold energyAt energy at *
    simp only [total_cons]
    rw [total_linear,total_linear,h (f j) (g j) (b j),ih]

variable [Roots R]

theorem tail_trace {z : C R} (hp : 0 < β) (hd : norm z ≤ D^2)
    (he : β*norm z ≤ (1-β)*E) : norm z ≤ (tailT D β E)^2 := by
  have hh : norm z ≤ (1-β)*E/β := (le_div hp).mpr (by grind)
  have he' := sq _ (le_trans (norm_nn z) hh)
  unfold tailT
  rw [ite_eq_right (show β ≠ 0 by grind)]
  unfold smaller
  split
  · exact hd
  · rw [he']; exact hh

/-- Weighted replacement, uniform in the linear observations.
Every new letter has norm-one coefficients and satisfies (19). -/
theorem balanced_tail (hw : ∀ i ∈ L, 0 ≤ w i) (hs : total L w ≤ β)
    (ht : total L (fun i => w i*norm (t i)) ≤ (1-β)*E)
    (hd : ∀ a, unitVector L a → norm (observation L a t) ≤ D^2) :
    ∃ (S : List (List (C R))) (u : R), 0 ≤ u ∧ total S (fun _ => u)=β ∧
      (∀ a ∈ S, unitVector L a ∧ norm (observation L a t) ≤ (tailT D β E)^2) ∧
      Mixed L w S u := by
  obtain ⟨S,u,hu,hm,hz,_,ha,hc⟩ := balanced_family w t L β hw hs
  refine ⟨S,u,hu,?_,?_,hc⟩
  · rw [total_const]
    grind
  intro a h
  obtain ⟨hl,hn,he⟩ := ha a h
  have hb : 0 < β := by
    have := total_nn L hw
    by_cases h0 : β=0
    · rw [(hz h0).1] at h; contradiction
    grind
  exact ⟨⟨hl,hn⟩,tail_trace hb (hd a ⟨hl,hn⟩) (by unfold observation; rw [he]; exact ht)⟩

end Phase

end
end PPT.Finite

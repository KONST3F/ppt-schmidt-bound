import PPT.Finite.Phase
import PPT.Analytic.Sums

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Adaptive phase trees

Columns and functionals are encoded by their values on a list of labels.
Every pair of children cancels cross terms for *all* functionals, even
though their common phase depends on the trace along this particular path.
-/
namespace Phase
open PPT.Analytic
variable {I : Type v} {J : Type w}

/-- Evaluation of a linear combination in the given order. -/
def eval : List I → List (C R) → (I → C R) → C R
  | i::L, p::a, f => plus (times p (f i)) (eval L a f)
  | _, _, _ => zero

theorem length_pairs (A : List I) (u v : I → J) :
    (A.flatMap (fun x => [u x, v x])).length = 2*A.length := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_pairs (A : List I) (u v : I → J) (F : J → R)
    (G : I → R) (k : R) (h : ∀ a, F (u a)+F (v a) = 2*(G a+k)) :
    total (A.flatMap (fun a => [u a,v a])) F = 2*(total A G + (A.length:R)*k) := by
  induction A with
  | nil =>
    simp only [List.flatMap_nil,total_nil,List.length_nil,Semiring.natCast_zero]
    grind
  | cons i A ih =>
    rw [List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append]
    rw [total_cons,total_cons,ih,total_cons,List.length_cons,Semiring.natCast_succ]
    have := h i
    grind

variable [Roots R]

def next (w : I → R) (t : I → C R) (i : I) (L : List I) (a : List (C R)) :=
  pivot (w i) (eval L a t) (t i)

/-- The pivot at a node is chosen before its sign. -/
def tree (w : I → R) (t : I → C R) : List I → List (List (C R))
  | [] => [[]]
  | i::L => (tree w t L).flatMap (fun a => [next w t i L a :: a, flip (next w t i L a) :: a])

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem tree_length (w : I → R) (t : I → C R) (L : List I) :
    (tree w t L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [tree,length_pairs,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem leaf_trace (w : I → R) (t : I → C R) (L : List I)
    (hw : ∀ i ∈ L, 0 ≤ w i) (a : List (C R)) (ha : a ∈ tree w t L) :
    a.map norm = L.map w ∧
    norm (eval L a t) = total L (fun i => w i*norm (t i)) := by
  induction L generalizing a with
  | nil =>
    simp only [tree,List.mem_singleton] at ha
    subst a
    simp only [List.map_nil,eval,norm,zero,total_nil]
    grind
  | cons i L ih =>
    rw [tree,List.mem_flatMap] at ha
    obtain ⟨b,hb,h⟩ := ha
    obtain ⟨hmap,htrace⟩ := ih (fun j hj => hw j (by simp [hj])) b hb
    obtain ⟨hp,hl,hr⟩ := split_pivot (hw i (by simp)) (eval L b t) (t i)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · simp only [List.map_cons,next,hmap,hp,eval,hl,htrace,total_cons]
      grind
    · simp only [List.map_cons,next,norm_flip,hmap,hp,eval,hr,htrace,total_cons]
      grind

/-- All mixed coefficients, real and imaginary, have the prescribed sum. -/
theorem tree_moment (w : I → R) (t f g : I → C R) (b : Bool) (L : List I)
    (hw : ∀ i ∈ L, 0 ≤ w i) :
    total (tree w t L) (fun a => pair b (eval L a f) (eval L a g)) =
      ((tree w t L).length:R) * total L (fun i => w i*pair b (f i) (g i)) := by
  induction L with
  | nil =>
    cases b <;> simp only [tree,total_cons,total_nil,eval,pair,zero] <;> grind
  | cons i L ih =>
    let G := fun a => pair b (eval L a f) (eval L a g)
    have h (a : List (C R)) :
        pair b (eval (i::L) (next w t i L a :: a) f) (eval (i::L) (next w t i L a :: a) g) +
        pair b (eval (i::L) (flip (next w t i L a) :: a) f)
          (eval (i::L) (flip (next w t i L a) :: a) g) =
        2*(G a + w i*pair b (f i) (g i)) := by
      simp only [eval,next,G]
      rw [pair_children,(split_pivot (hw i (by simp)) _ _).1]
    rw [tree,total_pairs _ _ _ _ G _ h,length_pairs,total_cons]
    unfold G
    rw [ih (fun j hj => hw j (by simp [hj])),Semiring.natCast_mul]
    grind

end Phase

end
end PPT.Finite

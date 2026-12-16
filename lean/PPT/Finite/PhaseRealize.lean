import PPT.Finite.PhaseScalar

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Realizing balanced coefficient vectors

The artificial zero column is discarded, giving coefficient norm at
most one. A single supported vector realizes all linear observations.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
variable {K : Type} [Field K] [Hermitian K] {I : Type} {n m : Nat}

omit [Hermitian K] in
theorem sum_same (A : List I) (f g : I → K) (h : ∀ i ∈ A, f i=g i) :
    PPT.total A f=PPT.total A g := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    change f i+PPT.total A f=g i+PPT.total A g
    rw [h i (by simp),ih (fun j hj => h j (by simp [hj]))]

theorem realize (L : Coordinates K R) (h : Complete L)
    (A : List I) (hn : A.Nodup) (a : List (C R)) (hl : a.length=A.length) :
    ∃ w : I → K, (∀ i, i ∉ A → w i = 0) ∧
      L.re (normSq A w) = PPT.Analytic.total a norm ∧
      ∀ f : I → K, read L (PPT.total A (fun i => w i*f i)) =
        eval A a (fun i => read L (f i)) := by
  classical
  induction A generalizing a with
  | nil =>
    cases a with
    | nil => exact ⟨fun _ => 0,fun _ _ => rfl,L.toReadout.zero,fun _ => read_zero L⟩
    | cons => contradiction
  | cons i A ih =>
    cases a with
    | nil => contradiction
    | cons p a =>
      obtain ⟨h0,hA⟩ := List.nodup_cons.mp hn
      obtain ⟨u,hu,hw,hf⟩ := ih hA a (by simp only [List.length_cons,Nat.succ.injEq] at hl; exact hl)
      obtain ⟨z,hz⟩ := h p
      let w := fun j => if j=i then z else u j
      have wi : w i=z := ite_eq_left rfl
      have wA : ∀ j ∈ A, w j=u j := by
        intro j hj
        exact ite_eq_right (by intro h'; subst j; contradiction)
      refine ⟨w,?_,?_,?_⟩
      · intro j hj
        simp only [List.mem_cons,_root_.not_or] at hj
        unfold w
        rw [ite_eq_right hj.1,hu j hj.2]
      · have he : normSq A w = normSq A u :=
          sum_same A _ _ (fun j hj => by rw [wA j hj])
        change L.re (sq (w i)+normSq A w) = norm p+PPT.Analytic.total a norm
        rw [L.add,wi,read_norm,hz,he,hw]
      · intro f
        have he : PPT.total A (fun j => w j*f j) = PPT.total A (fun j => u j*f j) :=
          sum_same A _ _ (fun j hj => by rw [wA j hj])
        change read L (w i*f i+PPT.total A (fun j => w j*f j)) = _
        rw [read_add,wi,read_product L h,hz,he,hf f,eval]

theorem realize_unit (L : Coordinates K R) (h : Complete L)
    (A : List I) (hn : A.Nodup) (a : List (C R)) (ha : unitVector A a) :
    ∃ w : I → K, (∀ i, i ∉ A → w i = 0) ∧
      L.re (normSq A w) ≤ 1 ∧
      ∀ f : I → K, read L (PPT.total A (fun i => w i*f i)) =
        observation A a (fun i => read L (f i)) := by
  cases a with
  | nil =>
    have := ha.1
    contradiction
  | cons p a =>
    have hl := ha.1
    simp only [padded,List.length_cons,Nat.succ.injEq,List.length_map] at hl
    obtain ⟨w,h0,hw,hf⟩ := realize L h A hn a hl
    refine ⟨w,h0,?_,?_⟩
    · have hp := ha.2
      rw [PPT.Analytic.total_cons] at hp
      have := norm_nn p
      grind
    · intro f
      have eq (A : List I) (a : List (C R)) (t : I → C R) :
          eval (A.map some) a (padFun t)=eval A a t := by
        induction A generalizing a with
        | nil => simp only [List.map_nil,eval]
        | cons i A ih =>
          cases a with
          | nil => simp only [List.map_cons,eval]
          | cons z b => rw [List.map_cons,eval,eval,ih]; rfl
      rw [hf f,observation,padded,eval,eq]
      have hzero (z : C R) : plus (times p zero) z=z := by
        cases z
        simp only [plus,times,zero,C.mk.injEq]
        grind
      exact (hzero _).symm

end Phase

end
end PPT.Finite

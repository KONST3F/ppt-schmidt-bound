import PPT.Finite.PhaseTree

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Normalized, trace-balanced combinations

For positive total mass the leaves yield unit coefficient vectors. Their
(common) trace modulus is the square root of the weighted mean square.
We also allow a budget larger than the total mass by adding a zero column.
-/
namespace Phase
open PPT.Analytic Roots
variable {I : Type v} {J : Type w}

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_map (L : List I) (f : I → J) (g : J → R) :
    total (L.map f) g = total L (fun i => g (f i)) := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.map_cons,total_cons,total_cons,ih]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_scaled (L : List I) (a : List (C R)) (r : R) (f : I → C R) :
    eval L (a.map (scale r)) f = scale r (eval L a f) := by
  induction L generalizing a with
  | nil => simp only [eval,zero,scale]; grind
  | cons i L ih =>
    cases a with
    | nil => simp only [List.map_nil,eval,zero,scale]; grind
    | cons p a =>
      rw [List.map_cons,eval,eval,ih]
      simp only [plus,times,scale,C.mk.injEq]
      grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_scaled (a : List (C R)) (r : R) :
    total (a.map (scale r)) norm = r^2 * total a norm := by
  rw [total_map]
  simp only [norm_scale]
  rw [total_scale]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_norm {L : List I} {w : I → R} {a : List (C R)}
    (h : a.map norm = L.map w) :
    a.length = L.length ∧ total a norm = total L w := by
  have he := congrArg List.length h
  simp only [List.length_map] at he
  have hh := congrArg (fun z => total z (fun x => x)) h
  simp only [total_map] at hh
  exact ⟨he,hh⟩

theorem length_pos {A : List I} (h : 0 < A.length) : 0 < (A.length : R) := by
  cases hn : A.length with
  | zero => omega
  | succ n =>
    rw [Semiring.natCast_succ]
    have := natCast_nonneg (R := R) (a := n)
    grind

variable [Roots R]

theorem reciprocal_square {β : R} (hβ : 0 < β) : (1/root β)^2*β = 1 := by
  have hs := sq β (show 0 ≤ β by grind)
  have hn : root β ≠ 0 := by
    intro h
    rw [h] at hs
    grind
  have := congrArg (fun x => x^2) (Field.div_mul_cancel (x := (1:R)) hn)
  grind

/-- Normalize all leaves at once. The same positive weights work
simultaneously for every pair of linear observations. -/
theorem balanced_positive (w : I → R) (t : I → C R) (L : List I) (β : R)
    (hw : ∀ i ∈ L, 0 ≤ w i) (hs : total L w = β) (hβ : 0 < β) :
    ∃ (S : List (List (C R))) (u : R), 0 < u ∧ u*(S.length:R)=β ∧
      S.length=2^L.length ∧
      (∀ a ∈ S, a.length=L.length ∧ total a norm=1 ∧
        β*norm (eval L a t) = total L (fun i => w i*norm (t i))) ∧
      (∀ (f g : I → C R) (b : Bool),
        total S (fun a => u*pair b (eval L a f) (eval L a g)) =
        total L (fun i => w i*pair b (f i) (g i))) := by
  let A := tree w t L
  let r := 1/root β
  let u := β / (A.length:R)
  have hn : A.length = 2^L.length := tree_length w t L
  have hp : 0 < (A.length:R) := length_pos (by rw [hn]; exact Nat.pow_pos (by decide))
  have hu : u*(A.length:R)=β := Field.div_mul_cancel (by grind)
  have hr : r^2 * β = 1 := reciprocal_square hβ
  refine ⟨A.map (List.map (scale r)),u,pos_div hβ hp,?_,?_,?_,?_⟩
  · rw [List.length_map,hu]
  · rw [List.length_map,hn]
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hmap,he⟩ := leaf_trace w t L hw x hx
    obtain ⟨hl,hm⟩ := total_norm hmap
    rw [List.length_map,hl,total_scaled,hm,hs,hr,eval_scaled,norm_scale,he]
    grind
  · intro f g b
    rw [total_map]
    simp only [eval_scaled,pair_scale]
    rw [total_scale,total_scale]
    have hm : total A (fun x => pair b (eval L x f) (eval L x g)) =
        (A.length:R)*total L (fun i => w i*pair b (f i) (g i)) :=
      tree_moment w t f g b L hw
    rw [hm]
    have hc : u*r^2*(A.length:R) = 1 := by grind
    grind


/-- The extra label represents a zero column; none of the functionals
sees it, but it absorbs unused mass before normalization. -/
def padded (L : List I) := none :: L.map some

def padWeight (L : List I) (w : I → R) (β : R) : Option I → R
  | none => β-total L w
  | some i => w i

def padFun (f : I → C R) : Option I → C R
  | none => zero
  | some i => f i

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem padded_moment (w : I → R) (β : R) (L : List I) (f g : I → C R) (b : Bool) :
    total (padded L) (fun i => padWeight L w β i * pair b (padFun f i) (padFun g i)) =
      total L (fun i => w i*pair b (f i) (g i)) := by
  rw [padded,total_cons,total_map]
  cases b <;> simp only [padWeight,padFun,pair,zero] <;> grind

omit [Roots R] in
theorem padded_weights (w : I → R) (β : R) (L : List I)
    (hw : ∀ i ∈ L, 0 ≤ w i) (hs : total L w ≤ β) :
    (∀ i ∈ padded L, 0 ≤ padWeight L w β i) ∧ total (padded L) (padWeight L w β) = β := by
  constructor
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · simp only [padWeight]
      grind
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact hw i hi
  · rw [padded,total_cons,total_map]
    simp only [padWeight]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem total_zero (L : List I) (w : I → R) (h : ∀ i ∈ L, w i = 0) : total L w = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [total_cons,h i (by simp),ih (fun j hj => h j (by simp [hj]))]
    grind

/-- Trace balancing for any nonnegative budget. For zero budget no
matrix is required; otherwise the normalized family uses one zero
column, and has equal positive weights. Multiplicities are intentional. -/
theorem balanced_family (w : I → R) (t : I → C R) (L : List I) (β : R)
    (hw : ∀ i ∈ L, 0 ≤ w i) (hs : total L w ≤ β) :
    ∃ (S : List (List (C R))) (u : R), 0 ≤ u ∧ u*(S.length:R)=β ∧
      (β=0 → S=[] ∧ u=0) ∧ (0<β → S.length=2^(L.length+1) ∧ 0<u) ∧
      (∀ a ∈ S, a.length=(padded L).length ∧ total a norm=1 ∧
        β*norm (eval (padded L) a (padFun t)) = total L (fun i => w i*norm (t i))) ∧
      (∀ (f g : I → C R) (b : Bool),
        total S (fun a =>
          u*pair b (eval (padded L) a (padFun f)) (eval (padded L) a (padFun g))) =
        total L (fun i => w i*pair b (f i) (g i))) := by
  have hn := total_nn L hw
  by_cases h : β=0
  · refine ⟨[],0,by grind,by grind,by simp,by grind,by simp,?_⟩
    intro f g b
    rw [total_nil]
    symm
    apply total_zero
    intro i hi
    have := each_le_total L hw hi
    have := hw i hi
    grind
  have hp : 0 < β := by grind
  obtain ⟨hw',hs'⟩ := padded_weights w β L hw hs
  obtain ⟨S,u,hu,hm,hl,ha,hc⟩ :=
    balanced_positive (padWeight L w β) (padFun t) (padded L) β hw' hs' hp
  refine ⟨S,u,by grind,hm,by grind,?_,?_,?_⟩
  · intro _
    simp only [padded,List.length_cons,List.length_map] at hl
    exact ⟨hl,hu⟩
  · intro a hmem
    have ht := padded_moment w β L t t false
    simp only [norm_pair] at ht
    obtain ⟨hx,hy,hz⟩ := ha a hmem
    exact ⟨hx,hy,hz.trans ht⟩
  · intro f g b
    exact (hc (padFun f) (padFun g) b).trans (padded_moment w β L f g b)

end Phase

end
end PPT.Finite

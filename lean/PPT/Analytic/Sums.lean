import PPT.Analytic.Parameters

/-!
# Real finite sums for the spectral estimates

Index lists handle multisets of eigenvalues. All positivity and
Cauchy--Schwarz steps are explicit.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

variable {I : Type v} {J : Type w}

/-- Sum over a list, counting multiplicity. -/
def total (L : List I) (f : I → R) : R :=
  L.foldr (fun i z => f i + z) 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_nil (f : I → R) : total [] f = 0 := rfl
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_cons (i : I) (L : List I) (f : I → R) :
    total (i::L) f = f i + total L f := rfl

theorem total_mono (L : List I) {f g : I → R}
    (h : ∀ i ∈ L, f i ≤ g i) : total L f ≤ total L g := by
  induction L with
  | nil => rw [total_nil,total_nil]; grind
  | cons i L ih =>
    rw [total_cons,total_cons]
    have := h i (by simp)
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    grind

theorem total_nn (L : List I) {f : I → R}
    (h : ∀ i ∈ L, 0 ≤ f i) : 0 ≤ total L f := by
  induction L with
  | nil => rw [total_nil]; grind
  | cons i L ih =>
    rw [total_cons]
    have := h i (by simp)
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    grind

theorem each_le_total (L : List I) {f : I → R} (h : ∀ i ∈ L, 0 ≤ f i)
    {i : I} (hi : i ∈ L) : f i ≤ total L f := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    rw [total_cons]
    have hrest := fun k hk => h k (List.mem_cons_of_mem j hk)
    rcases List.mem_cons.mp hi with rfl | hm
    · have := total_nn L hrest
      grind
    · have := h j (by simp)
      have := ih hrest hm
      grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_const (L : List I) (a : R) :
    total L (fun _ => a) = (L.length : R) * a := by
  induction L with
  | nil => rw [total_nil,List.length_nil,Semiring.natCast_zero]; grind
  | cons i L ih =>
    rw [total_cons,ih,List.length_cons,Semiring.natCast_succ]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_scale (L : List I) (a : R) (f : I → R) :
    total L (fun i => a*f i) = a*total L f := by
  induction L with
  | nil => rw [total_nil,total_nil]; grind
  | cons i L ih => rw [total_cons,total_cons,ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_scale_right (L : List I) (a : R) (f : I → R) :
    total L (fun i => f i*a) = total L f*a := by
  induction L with
  | nil => rw [total_nil,total_nil]; grind
  | cons i L ih => rw [total_cons,total_cons,ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_add (L : List I) (f g : I → R) :
    total L (fun i => f i+g i) = total L f + total L g := by
  induction L with
  | nil => rw [total_nil,total_nil,total_nil]; grind
  | cons i L ih => rw [total_cons,total_cons,total_cons,ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_sub (L : List I) (f g : I → R) :
    total L (fun i => f i-g i) = total L f - total L g := by
  induction L with
  | nil => rw [total_nil,total_nil,total_nil]; grind
  | cons i L ih => rw [total_cons,total_cons,total_cons,ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_exchange (L : List I) (M : List J) (f : I → J → R) :
    total L (fun i => total M (f i)) = total M (fun j => total L (fun i => f i j)) := by
  induction L with
  | nil =>
    simp only [total_nil,total_const]
    grind
  | cons i L ih =>
    simp only [total_cons,ih,total_add]

/-- Cauchy's inequality for the sum against the constant function,
obtained by summing `2 x y ≤ x² + y²` over ordered pairs. -/
theorem sum_squared (L : List I) (f : I → R) :
    (total L f)^2 ≤ (L.length : R)*total L (fun i => (f i)^2) := by
  have hh (i : I) : 2*f i*total L f ≤ (L.length : R)*(f i)^2 + total L (fun j => (f j)^2) := by
    have := total_mono L (f := fun j => 2*f i*f j)
      (g := fun j => (f i)^2+(f j)^2) (fun j _ => by
        have hsq : 0 ≤ (f i-f j)^2 := sq_nonneg
        grind)
    rw [total_scale,total_add,total_const] at this
    exact this
  have h := total_mono L (f := fun i => 2*f i*total L f)
    (g := fun i => (L.length : R)*(f i)^2 + total L (fun j => (f j)^2))
    (fun i _ => hh i)
  rw [total_scale_right,total_scale,total_add,total_scale,total_const] at h
  grind

end PPT.Analytic

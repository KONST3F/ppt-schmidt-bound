import PPT.Analytic.Sums

/-!
# From a spectral count and row contraction to the scalar trace bounds

We work with real data: eigenvalues of the pencil product and squared
moduli of entries of a symmetric contraction. The passage from the original
complex matrices to those data is not assumed to be a Lean theorem.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

variable {I : Type v}

/-- The first inertia bound. The two lists have sizes `d(d−1)/2` and
`d(d+1)/2`; only the first list has a pointwise constraint. -/
theorem first_inertia (L M : List R) {d c : R}
    (hc : 0 ≤ c) (hcd : c*(d+1) = d-1)
    (hL : 2*(L.length : R) = d*(d-1)) (hM : 2*(M.length : R) = d*(d+1))
    (hneg : ∀ t ∈ L, t ≤ -1) :
    d^2*c + 2*c*(total L id + total M id) ≤
      total L (fun t => t^2) + total M (fun t => t^2) := by
  have hn := total_mono L (f := fun _ => 1+2*c) (g := fun t => t^2-2*c*id t) (by
    intro t ht
    have := hneg t ht
    have := mul_nonneg (show 0 ≤ -1-t by grind) (show 0 ≤ 1-t+2*c by grind)
    simp only [id]
    grind)
  have hp := total_mono M (f := fun _ => -(c^2)) (g := fun t => t^2-2*c*id t) (by
    intro t _
    have := sq_nonneg (a := t-c)
    simp only [id]
    grind)
  rw [total_const,total_sub,total_scale] at hn hp
  have hK : (M.length : R)*c = (L.length : R) := by
    have := congrArg (fun z => z*c) hM
    have := congrArg (fun z => z*d) hcd
    grind
  have := congrArg (fun z => z*c) hK
  have := congrArg (fun z => z*c) hL
  have := congrArg (fun z => z*d) hcd
  grind

/-- Squared moduli `G(i,j) = |tr(YᵢYⱼ)/d|²`. -/
structure RowData (L : List I) (G : I → I → R) : Prop where
  nn : ∀ i ∈ L, ∀ j ∈ L, 0 ≤ G i j
  symm : ∀ i ∈ L, ∀ j ∈ L, G i j = G j i
  contract : ∀ i ∈ L, total L (G i) ≤ 1

/-- Weighted normalized trace of the square. -/
def energy (L : List I) (w : I → R) (G : I → I → R) : R :=
  total L (fun i => total L (fun j => w i*w j*G i j))

/-- The arithmetic-mean bound on the pair of weights. -/
theorem energy_le_squares (L : List I) (w : I → R) (G : I → I → R)
    (H : RowData L G) : energy L w G ≤ total L (fun i => (w i)^2) := by
  have hrow (i) (hi : i ∈ L) :
      total L (fun j => (w i)^2*G i j) ≤ (w i)^2 := by
    rw [total_scale]
    have := mul_le_mul_of_nonneg_left (H.contract i hi) (sq_nonneg (a := w i))
    grind
  let A := fun i j => (w i)^2*G i j
  let B := fun i j => w i*w j*G i j
  have hmain (i) (hi : i ∈ L) :
      2*total L (B i) ≤ total L (A i) + total L (fun j => A j i) := by
    rw [← total_scale,← total_add]
    apply total_mono
    intro j hj
    have := mul_nonneg (sq_nonneg (a := w i-w j)) (H.nn i hi j hj)
    unfold A B
    rw [H.symm j hj i hi]
    grind
  have hdouble := total_mono L (f := fun i => 2*total L (B i))
    (g := fun i => total L (A i) + total L (fun j => A j i)) hmain
  rw [total_scale,total_add,←total_exchange L L A] at hdouble
  have hsingle := total_mono L (f := fun i => total L (A i))
    (g := fun i => (w i)^2) hrow
  change total L (fun i => total L (B i)) ≤ _
  grind

/-- The total of the squared weights is at most the largest weight
when the nonnegative weights sum to one. -/
theorem weight_squares (L : List I) (w : I → R) {b : R}
    (hw : ∀ i ∈ L, 0 ≤ w i) (hmax : ∀ i ∈ L, w i ≤ b) (ht : total L w = 1) :
    total L (fun i => (w i)^2) ≤ b := by
  have hh := total_mono L (f := fun i => (w i)^2) (g := fun i => b*w i) (by
    intro i hi
    have := mul_le_mul_of_nonneg_right (hmax i hi) (hw i hi)
    grind)
  rw [total_scale,ht] at hh
  grind

/-- A nonnegative list has sum of squares bounded by the square of its sum. -/
theorem squares_le_sum_sq (L : List I) (w : I → R) (hw : ∀ i ∈ L, 0 ≤ w i) :
    total L (fun i => (w i)^2) ≤ (total L w)^2 := by
  have hh := total_mono L (f := fun i => (w i)^2) (g := fun i => total L w*w i) (by
    intro i hi
    have := mul_le_mul_of_nonneg_right (each_le_total L hw hi) (hw i hi)
    grind)
  rw [total_scale] at hh
  grind

private theorem tail_rows {i : I} {L : List I} {G : I → I → R}
    (H : RowData (i::L) G) : RowData L G := by
  have mem := fun j (hj : j ∈ L) => List.mem_cons_of_mem i hj
  refine ⟨fun j hj k hk => H.nn j (mem j hj) k (mem k hk),
    fun j hj k hk => H.symm j (mem j hj) k (mem k hk), ?_⟩
  intro j hj
  have := H.nn j (mem j hj) i (by simp)
  have h := H.contract j (mem j hj)
  rw [total_cons] at h
  grind

private theorem split_energy (i : I) (L : List I) (w : I → R) (G : I → I → R)
    (H : RowData (i::L) G) :
    energy (i::L) w G = (w i)^2*G i i +
      2*total L (fun j => w i*w j*G i j) + energy L w G := by
  have he : total L (fun j => w j*w i*G j i) = total L (fun j => w i*w j*G i j) := by
    have hh j (hj : j ∈ L) : w j*w i*G j i = w i*w j*G i j := by
      rw [H.symm j (List.mem_cons_of_mem _ hj) i (by simp)]
      grind
    apply Std.IsPartialOrder.le_antisymm
    · exact total_mono L (fun j hj => by rw [hh j hj]; grind)
    · exact total_mono L (fun j hj => by rw [hh j hj]; grind)
  unfold energy
  simp only [total_cons,total_add]
  rw [he]
  grind

/-- Separating the leading row and column of the weighted sum. -/
theorem energy_refined (i : I) (L : List I) (w : I → R) (G : I → I → R)
    (H : RowData (i::L) G) (hw : ∀ j ∈ i::L, 0 ≤ w j) :
    energy (i::L) w G ≤ (w i)^2*G i i +
      2*w i*(total L w)*(1-G i i) + (total L w)^2 := by
  have hi : i ∈ i::L := by simp
  have hw' := fun j (hj : j ∈ L) => hw j (List.mem_cons_of_mem _ hj)
  have eL := energy_le_squares L w G (tail_rows H)
  have eTail := squares_le_sum_sq L w hw'
  have eJoint := total_mono L (f := fun j => w i*w j*G i j)
    (g := fun j => (w i*total L w)*G i j) (by
      intro j hj
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (each_le_total L hw' hj) (hw i hi))
        (H.nn i hi j (List.mem_cons_of_mem _ hj)))
  rw [total_scale] at eJoint
  have hci := H.contract i hi
  rw [total_cons] at hci
  have := mul_le_mul_of_nonneg_left hci (mul_nonneg (hw i hi) (total_nn L hw'))
  rw [split_energy i L w G H]
  grind

/-- The input to the pencil estimate, separated from the analytic cutoff:
a list of real eigenvalues with its inertia split, a symmetric nonnegative
matrix of squared moduli with row sums at most one, the normalized trace
identities and the leading weight. A zero-weight or zero-matrix padding
index is permitted. -/
def PencilData (d : Nat) (x c β a μ : R) : Prop :=
  ∃ (L M : List R) (I : Type) (i : I) (J : List I) (w : I → R) (G : I → I → R),
    2*(L.length : R) = (d : R)*((d : R)-1) ∧
    2*(M.length : R) = (d : R)*((d : R)+1) ∧
    (∀ t ∈ L, t ≤ -1) ∧
    (1-β)*μ^2 ≤ x^2*(total L id + total M id) ∧
    x^2*(total L (fun t => t^2)+total M (fun t => t^2)) = energy (i::J) w G ∧
    RowData (i::J) G ∧
    (∀ j ∈ i::J, 0 ≤ w j) ∧
    (∀ j ∈ i::J, w j ≤ 1-β) ∧
    w i = 1-β ∧ total J w = β ∧ G i i = (1-x+a*x)^2 ∧
    c*((d : R)+1) = (d : R)-1

/-- Converts the finite spectral data into the normalized trace bounds.
Only the inertia counts, trace identities and row estimates are required;
there is no assumption of normality of the underlying matrices. -/
theorem pencil_bounds {d : Nat} {x c β a μ : R} (hdx : (d : R)*x = 1)
    (hx : 0 < x) (h32 : 32*x ≤ 1) (H : PencilData d x c β a μ) :
    c*(1+x) = 1-x ∧ 0 ≤ β ∧ c ≤ 1-β ∧ c ≤ (1-β)^2+β^2 ∧
    2*c*(1-β)*μ^2 ≤ surplus x c β a := by
  obtain ⟨L,M,I,i,J,w,G,hL,hM,hneg,hT,hE,Hg,hw,hmax,hwi,hβ,hii,hcd⟩ := H
  have hc : c*(1+x) = 1-x := by
    have := congrArg (fun z => z*x) hcd
    have := congrArg (fun z => z*c) hdx
    grind
  have hcr := (c_range hx h32 hc).1
  have hc0 : 0 ≤ c := by grind
  have hw' := fun j (hj : j ∈ J) => hw j (List.mem_cons_of_mem _ hj)
  have he := first_inertia L M hc0 hcd hL hM hneg
  have hs := mul_le_mul_of_nonneg_left he (sq_nonneg (a := x))
  have ht := mul_le_mul_of_nonneg_left hT hc0
  have heq : x^2*(d : R)^2*c = c := by
    have := congrArg (fun z => z^2*c) hdx
    grind
  have hlo : c+2*c*(1-β)*μ^2 ≤ energy (i::J) w G := by grind
  have hw0 := hw i (by simp)
  have := mul_nonneg (mul_nonneg hc0 hw0) (sq_nonneg (a := μ))
  have he0 : c ≤ energy (i::J) w G := by rw [hwi] at *; grind
  have he1 := energy_le_squares (i::J) w G Hg
  have htotal : total (i::J) w = 1 := by rw [total_cons,hwi,hβ]; grind
  have he2 := weight_squares (i::J) w hw hmax htotal
  have he3 := squares_le_sum_sq J w hw'
  have he4 := energy_refined i J w G Hg hw
  have hhβ := total_nn J hw'
  refine ⟨hc,by grind,by grind,?_,?_⟩
  · rw [total_cons,hwi] at he1
    rw [hβ] at he3
    grind
  · rw [hwi,hβ,hii] at he4
    unfold surplus
    grind

end PPT.Analytic

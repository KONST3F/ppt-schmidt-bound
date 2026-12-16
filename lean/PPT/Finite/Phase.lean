import PPT.Finite.Base

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Phase balancing over a real field

A complex scalar is represented by its two real coordinates. For the
trace coordinate we choose the phase of a new column at each node
to eliminate the cross term. Its two signs preserve all other mixed
second moments by averaging over the two children.
-/
namespace Phase
open Roots

structure C (R : Type u) where
  re : R
  im : R

def zero : C R := ⟨0,0⟩
def one : C R := ⟨1,0⟩
def plus (z w : C R) : C R := ⟨z.re+w.re,z.im+w.im⟩
def times (z w : C R) : C R := ⟨z.re*w.re-z.im*w.im,z.re*w.im+z.im*w.re⟩
def scale (a : R) (z : C R) : C R := ⟨a*z.re,a*z.im⟩
def flip (z : C R) : C R := ⟨-z.re,-z.im⟩
def norm (z : C R) : R := z.re^2+z.im^2

/-- False selects the real part of conj(z)w, true the imaginary part. -/
def pair (imaginary : Bool) (z w : C R) : R :=
  if imaginary then z.re*w.im-z.im*w.re else z.re*w.re+z.im*w.im

variable {b : Bool}

theorem norm_nn (z : C R) : 0 ≤ norm z := by
  have := sq_nonneg (a := z.re)
  have := sq_nonneg (a := z.im)
  unfold norm; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pair_scale (a : R) (z w : C R) :
    pair b (scale a z) (scale a w) = a^2*pair b z w := by
  cases b <;> simp only [pair,scale] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_scale (a : R) (z : C R) : norm (scale a z) = a^2*norm z := by
  simp only [norm,scale]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_flip (z : C R) : norm (flip z) = norm z := by
  simp only [norm,flip]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_pair (z : C R) : pair false z z = norm z := by
  simp only [norm,pair]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pair_children (p z w f g : C R) :
    pair b (plus (times p f) z) (plus (times p g) w) +
    pair b (plus (times (flip p) f) z) (plus (times (flip p) g) w) =
    2*(pair b z w+norm p*pair b f g) := by
  cases b <;> simp only [pair,plus,times,flip,norm] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_child (p z f : C R) (h : pair false z (times p f) = 0) :
    norm (plus (times p f) z) = norm z + norm p*norm f := by
  simp only [pair,times] at h
  simp only [norm,plus,times]
  grind

variable [Roots R]

def phase (z f : C R) : C R := by
  classical
  let A := z.re*f.re+z.im*f.im
  let B := z.im*f.re-z.re*f.im
  let N := A^2+B^2
  exact if N = 0 then one else ⟨-B/root N,A/root N⟩

theorem unit_phase (z f : C R) :
    norm (phase z f) = 1 ∧ pair false z (times (phase z f) f) = 0 := by
  let A := z.re*f.re+z.im*f.im
  let B := z.im*f.re-z.re*f.im
  let N := A^2+B^2
  have hA := sq_nonneg (a := A)
  have hB := sq_nonneg (a := B)
  have hN : 0 ≤ N := by unfold N; grind
  have coord (p : C R) : pair false z (times p f) = A*p.re+B*p.im := by
    simp only [pair,times,A,B]; grind
  rw [coord]
  unfold phase
  dsimp only
  split
  next h =>
    change N = 0 at h
    have hz : A = 0 := by
      have hh : A^2 ≤ (0:R)^2 := by unfold N at h; grind
      have hu := PPT.Finite.of_sq (show (0:R) ≤ 0 by grind) hh
      have hl := PPT.Finite.of_sq (show (0:R) ≤ 0 by grind) (show (-A)^2 ≤ (0:R)^2 by grind)
      grind
    simp only [one,norm]
    grind
  next h =>
    change N ≠ 0 at h
    let r := root N
    have hh : r^2 = N := sq _ hN
    have hr : r ≠ 0 := by
      intro hz
      rw [hz] at hh
      grind
    change (-B/r)^2+(A/r)^2=1 ∧ A*(-B/r)+B*(A/r)=0
    constructor
    · have he := congrArg (fun z => z^2) (Field.div_mul_cancel (x := -B) hr)
      have he' := congrArg (fun z => z^2) (Field.div_mul_cancel (x := A) hr)
      have hmain : ((-B/r)^2+(A/r)^2)*r^2 = (1:R)*r^2 := by
        unfold N at hh
        grind
      exact le_antisymm ((mul_le_mul_iff_of_pos_right (sq_pos hr)).mp (by grind))
        ((mul_le_mul_iff_of_pos_right (sq_pos hr)).mp (by grind))
    · grind

def pivot (w : R) (z f : C R) := scale (root w) (phase z f)

/-- A phase and its negative adapt to the trace z of the parent. -/
theorem split_pivot {w : R} (hw : 0 ≤ w) (z f : C R) :
    norm (pivot w z f) = w ∧
    norm (plus (times (pivot w z f) f) z) = norm z + w*norm f ∧
    norm (plus (times (flip (pivot w z f)) f) z) = norm z + w*norm f := by
  obtain ⟨hu,hz⟩ := unit_phase z f
  have hp : norm (pivot w z f) = w := by
    unfold pivot; rw [norm_scale,sq _ hw,hu]; grind
  have hl : pair false z (times (pivot w z f) f) = 0 := by
    have := congrArg (fun t => root w*t) hz
    simp only [pivot,scale,pair,times] at this ⊢
    grind
  have hr : pair false z (times (flip (pivot w z f)) f) = 0 := by
    generalize pivot w z f = p at *
    simp only [pair,flip,times] at hl ⊢
    grind
  rw [norm_child _ _ _ hl,norm_child _ _ _ hr,norm_flip,hp]
  exact ⟨rfl,rfl,rfl⟩

end Phase

end
end PPT.Finite

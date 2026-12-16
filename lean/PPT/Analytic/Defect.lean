import PPT.Analytic.Pencil

/-!
# Defect bounds and the two spectral half-planes

These consequences of the trace estimate hold throughout `d ≥ 6`; they
do not assume that a positive square root of the total residual exists.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

variable {I : Type v}

/-- All dimensions from six on: the tail has weight at most `1/(d-1)`,
and `α ≥ 1/(3d)`. In particular taking a positive root of `α` in the
real-number argument does not presuppose the conclusion. -/
theorem defect_lower {x c β a : R}
    (hx : 0 < x) (h6 : 6*x ≤ 1) (hc : c*(1+x) = 1-x)
    (hβ : 0 ≤ β) (hb : c ≤ 1-β) (ht : c ≤ (1-β)^2+β^2)
    (hf : 0 ≤ surplus x c β a) (hu : 0 ≤ 1-x+a*x) :
    β*(1-x) ≤ x ∧ 5*β ≤ 1 ∧ x ≤ 3*a := by
  have hc7 : 5 ≤ 7*c := by apply cancel_pos (show 0 < 1+x by grind); grind
  have hβb := mul_le_mul_of_nonneg_right hb hβ
  have hβc := mul_le_mul_of_nonneg_right hc7 hβ
  have h5 : 5*β ≤ 1 := by grind
  have hx0 : 0 ≤ x := by grind
  have hx2 := mul_nonneg hx0 hx0
  have hx3 := mul_nonneg hx2 hx0
  have hx4 := mul_le_mul_of_nonneg_right h6 hx3
  have h0 : β*(1-x) ≤ x := by
    have := mul_le_mul_of_nonneg_right hβb (show 0 ≤ 1+x by grind)
    have := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1+x by grind)
    have := congrArg (fun z => z*β) hc
    grind
  have hu2 : c ≤ (1-x+a*x)^2 := by
    have hcb := mul_le_mul_of_nonneg_right (show c ≤ 1 by grind) hβ
    have hw := mul_nonneg hβ (show 0 ≤ 4*c-2+(1-3*c)*β by grind)
    have hp := mul_pos (show 0 < 1-β by grind) (show 0 < 1-3*β by grind)
    unfold surplus at hf
    apply cancel_pos hp
    grind
  have hsq : (3-3*x+x^2)^2 ≤ 9*c := by
    have he : c - (1-x)^2 = c * x^2 := by
      have := congrArg (fun z => z*(1-x)) hc
      grind
    have := mul_le_mul_of_nonneg_right hc7 hx2
    grind
  have h1 : 3-3*x+x^2 ≤ 3*(1-x+a*x) := by
    apply of_sq (by grind)
    grind
  exact ⟨h0,h5,cancel_pos hx (by grind)⟩

/-- Scalar data of the eigenvalues `uᵢ + i vᵢ`: the unit-disk bound,
length, defect sum and squared mean imaginary part. -/
def DiskData (x a r : R) (L : List I) (u v : I → R) : Prop :=
  (L.length : R)*x = 1 ∧ (∀ i ∈ L, (u i)^2 + (v i)^2 ≤ 1) ∧
  total L (fun i => 1-(u i)^2+(v i)^2) = 1-a ∧
  r^2 = (total L v)^2*x^2

/-- The imaginary-part estimate in (4), and separation from the
imaginary axis, from the unit-disk condition alone. -/
theorem disk_bounds {x a r : R} {L : List I} {u v : I → R}
    (hx : 0 < x) (H : DiskData x a r L u v) :
    a ≤ 1 ∧ 2*r^2 ≤ (1-a)*x ∧ ∀ i ∈ L, a ≤ (u i)^2 := by
  obtain ⟨hn,hunit,ha,hr⟩ := H
  let f := fun i => 1-(u i)^2+(v i)^2
  have hpt (i) (hi : i ∈ L) : 2*(v i)^2 ≤ f i := by
    have := hunit i hi
    unfold f
    grind
  have hnn (i) (hi : i ∈ L) : 0 ≤ f i := by
    have := hpt i hi
    have := sq_nonneg (a := v i)
    grind
  have htot := total_nn L hnn
  change total L f = 1-a at ha
  refine ⟨by grind,?_,?_⟩
  · have hs := total_mono L (f := fun i => 2*(v i)^2) (g := f) hpt
    rw [total_scale,ha] at hs
    have := mul_le_mul_of_nonneg_right hs (show 0 ≤ x by grind)
    have := mul_le_mul_of_nonneg_right (sum_squared L v) (sq_nonneg (a := x))
    have := congrArg (fun z => z*x*total L (fun i => (v i)^2)) hn
    grind
  · intro i hi
    have he := each_le_total L hnn hi
    change 1-(u i)^2+(v i)^2 ≤ total L f at he
    have := sq_nonneg (a := v i)
    grind

/-- Summing the real-part losses gives `Σ(1-|Re λᵢ|) ≤ 1-√α`.
The argument takes `zᵢ=|Re λᵢ|` and does not depend on sign choices. -/
theorem real_part_loss {a s : R} {L : List I} {z v : I → R}
    (hs : 0 ≤ s) (hs2 : s^2 = a) (hsep : ∀ i ∈ L, s ≤ z i)
    (hz : ∀ i ∈ L, z i ≤ 1)
    (ha : total L (fun i => 1-(z i)^2+(v i)^2) = 1-a) :
    total L (fun i => 1-z i) ≤ 1-s := by
  have ht := total_mono L (f := fun i => (1+s)*(1-z i))
    (g := fun i => 1-(z i)^2+(v i)^2) (by
      intro i hi
      have := mul_le_mul_of_nonneg_right (hsep i hi) (show 0 ≤ 1-z i by
        have := hz i hi
        grind)
      have := sq_nonneg (a := v i)
      grind)
  rw [total_scale,ha] at ht
  apply cancel_pos (show 0 < 1+s by grind)
  grind

end PPT.Analytic

import Std

/-!
Scalar stationarity in determinant-one local filtering without
differentiation, real square roots, or exponentials.
-/

namespace PPT.Low
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered

variable {R : Type u} [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def ReciprocalMin (a b : R) : Prop :=
  ∀ t : R, 0 < t → a+b ≤ a*t+b/t

/-- If a, b are nonnegative then the cost a t + b/t is minimized at
one only if they agree. Use t=(a+2b)/(2a+b), an algebraic witness. -/
theorem equal_of_reciprocal_min {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hmin : ReciprocalMin a b) : a=b := by
  by_cases hne : a=b
  · exact hne
  let L := a+2*b
  let U := 2*a+b
  have hp : 0 < a+b := by grind
  have hL : 0 < L := by unfold L; grind
  have hU : 0 < U := by unfold U; grind
  have dL : L≠0 := by grind
  have dU : U≠0 := by grind
  have ht : 0 < L/U := by
    rw [Field.div_eq_mul_inv]
    exact mul_pos hL (inv_pos_iff.mpr hU)
  have hh := mul_le_mul_of_nonneg_right (hmin (L/U) ht)
    (mul_nonneg (show 0 ≤ L by grind) (show 0 ≤ U by grind))
  have p : L/U*U=L := Field.div_mul_cancel dU
  have q : b/(L/U)*L=b*U := by rw [Field.div_div_right,Field.div_mul_cancel dL]
  have target : (a+b)*(L*U) ≤ a*L^2+b*U^2 := by grind
  unfold L U at target
  have hs : (a+b)*(a-b)^2 ≤ 0 := by grind
  have hn : a-b ≠ 0 := by grind
  have := mul_pos hp (sq_pos hn)
  grind

/-- Diagonal/rational Pauli tests on a two-dimensional Hermitian
marginal. Real and imaginary off-diagonal readouts use the same test. -/
structure MarginalMinima (a b x y : R) : Prop where
  diag_nn : 0 ≤ a ∧ 0 ≤ b
  re_nn : 0 ≤ a+b+2*x ∧ 0 ≤ a+b-2*x
  im_nn : 0 ≤ a+b+2*y ∧ 0 ≤ a+b-2*y
  diag : ReciprocalMin a b
  real : ReciprocalMin (a+b+2*x) (a+b-2*x)
  imag : ReciprocalMin (a+b+2*y) (a+b-2*y)

theorem scalar_marginal_of_minima {a b x y : R} (h : MarginalMinima a b x y) :
    a=b ∧ x=0 ∧ y=0 := by
  obtain ⟨⟨ha,hb⟩,⟨hxp,hxm⟩,⟨hyp,hym⟩,hz,hx,hy⟩ := h
  have e := equal_of_reciprocal_min ha hb hz
  have f := equal_of_reciprocal_min hxp hxm hx
  have g := equal_of_reciprocal_min hyp hym hy
  exact ⟨e,by grind,by grind⟩

end PPT.Low

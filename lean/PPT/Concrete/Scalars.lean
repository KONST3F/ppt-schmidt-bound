import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import PPT.DiskReadout
import PPT.TestMean
import PPT.Finite.Base

/-!
# Concrete real and complex scalar interfaces

All scalar hypotheses used by the abstract pressure and angular modules are
realized by the ordinary complete real field and its complexification.
-/

namespace PPT.Concrete

open scoped ComplexConjugate
open PPT.Inertia

noncomputable section

instance complexHermitian : PPT.Hermitian ℂ where
  bar := star
  bar_zero := star_zero _
  bar_one := star_one _
  bar_add := star_add
  bar_mul := fun z w => by rw [star_mul, mul_comm]
  bar_bar := star_star
  cone z := z.im = 0 ∧ 0 ≤ z.re
  cone_zero := ⟨Complex.zero_im, by rw [Complex.zero_re]⟩
  cone_add z w hz hw := by
    refine ⟨?_, ?_⟩
    · simp [Complex.add_im, hz.1, hw.1]
    · rw [Complex.add_re]
      exact add_nonneg hz.2 hw.2
  cone_norm z := by
    rw [Complex.star_def, Complex.mul_conj]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩
  pointed z w hz hw h := by
    have hr : z.re + w.re = 0 := by
      simpa only [Complex.add_re, Complex.zero_re] using congrArg Complex.re h
    apply Complex.ext
    · rw [Complex.zero_re]
      exact le_antisymm (hr ▸ le_add_of_nonneg_right hw.2) hz.2
    · simpa only [Complex.zero_im] using hz.1

@[simp] theorem bar_complex (z : ℂ) : PPT.bar z = star z := rfl

theorem cone_complex_iff (z : ℂ) : PPT.Hermitian.cone z ↔ z.im = 0 ∧ 0 ≤ z.re := Iff.rfl

theorem complex_of_real_im_zero {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, h]

theorem square_complex (z : ℂ) : PPT.Trace.sq z = (Complex.normSq z : ℂ) := by
  change z * star z = (Complex.normSq z : ℂ)
  rw [Complex.star_def, Complex.mul_conj]

theorem cone_squares {z : ℂ} (hz : PPT.Hermitian.cone z) : Squares z := by
  obtain ⟨hi, hr⟩ := (cone_complex_iff z).mp hz
  have he : PPT.Trace.sq (Real.sqrt z.re : ℂ) = z := by
    rw [square_complex, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hr]
    exact complex_of_real_im_zero hi
  rw [← he]
  exact Squares.norm _

theorem cone_iff_squares (z : ℂ) : PPT.Hermitian.cone z ↔ Squares z :=
  ⟨cone_squares, Squares.cone⟩

instance realRoots : PPT.Finite.Roots ℝ where
  root := Real.sqrt
  nn := Real.sqrt_nonneg
  sq := fun _ h => Real.sq_sqrt h

def complexCoordinates : Coordinates ℂ ℝ where
  re := Complex.re
  zero := Complex.zero_re
  one := Complex.one_re
  add := Complex.add_re
  real_mul z w hz := by
    rw [bar_complex, Complex.star_def] at hz
    rw [Complex.mul_re, Complex.conj_eq_iff_im.mp hz, zero_mul, sub_zero]
  pos z h := ((cone_complex_iff z).mp h).2
  im := Complex.im
  im_zero := Complex.zero_im
  im_add := Complex.add_im
  norm z := by rw [square_complex, Complex.ofReal_re, Complex.normSq_apply, pow_two, pow_two]
  second z := by rw [Complex.mul_re, pow_two, pow_two]

theorem realArch : Arch ℝ := by
  intro a b ha
  obtain ⟨k, hk⟩ := exists_nat_gt (b / a)
  exact ⟨k, (div_lt_iff₀ ha).mp hk⟩

/-- Components of an explicitly real complex scalar. -/
theorem coordinate_surjective (x y : ℝ) :
    ∃ z, complexCoordinates.re z = x ∧ complexCoordinates.im z = y :=
  ⟨⟨x, y⟩, rfl, rfl⟩

end
end PPT.Concrete


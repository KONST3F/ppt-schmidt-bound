import PPT.Concrete.DualPair
import PPT.Concrete.Atoms
import PPT.Concrete.PositiveStable

/-! Quadratic evaluation and diagonal weights in complex coordinates. -/

namespace PPT.Concrete

open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem tracePair_ket (W : Matrix I I ℂ) (v : I → ℂ) :
    tracePair W (ketProjector v) = quadRe W v := by
  unfold tracePair Matrix.trace quadRe
  congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply, ketProjector, Pi.star_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadRe_congruence (X : Matrix I J ℂ) (W : Matrix I I ℂ) (v : J → ℂ) :
    quadRe (Xᴴ * W * X) v = quadRe W (X *ᵥ v) := by
  unfold quadRe
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem quadRe_diagonal [DecidableEq I] (p : I → ℝ) (v : I → ℂ) :
    quadRe (Matrix.diagonal (fun i => (p i : ℂ))) v = ∑ i, p i * Complex.normSq (v i) := by
  unfold quadRe dotProduct
  simp_rw [Matrix.mulVec_diagonal]
  change Complex.reAddGroupHom (∑ i, star (v i) * ((p i : ℂ) * v i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star (v i) * ((p i : ℂ) * v i)).re = _
  rw [show star (v i) * ((p i : ℂ) * v i) = (p i : ℂ) * (v i * star (v i)) by ring,
    Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem quadRe_add (W V : Matrix I I ℂ) (x : I → ℂ) :
    quadRe (W + V) x = quadRe W x + quadRe V x := by
  unfold quadRe
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

theorem quadRe_scale (r : ℝ) (W : Matrix I I ℂ) (x : I → ℂ) :
    quadRe (r • W) x = r * quadRe W x := by
  unfold quadRe
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem quadRe_one [DecidableEq I] (x : I → ℂ) :
    quadRe (1 : Matrix I I ℂ) x = mass x := by
  rw [show (1 : Matrix I I ℂ) = Matrix.diagonal (fun _ => ((1:ℝ):ℂ)) by simp, quadRe_diagonal]
  simp [mass]

end
end PPT.Concrete


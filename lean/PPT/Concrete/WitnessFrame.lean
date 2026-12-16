import PPT.Concrete.Dual
import PPT.Concrete.Quad
import PPT.Concrete.Filters

/-! Separating witnesses, strict PPT, and a square diagonal ensemble. -/

namespace PPT.Concrete

open Set Metric Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {I A B : Type} [Fintype I] [DecidableEq I]

theorem partialTranspose_one [DecidableEq A] [DecidableEq B] :
    partialTranspose (1 : Matrix (A × B) (A × B) ℂ) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [partialTranspose, Matrix.one_apply, Prod.mk.injEq]
  simp [eq_comm (a := k) (b := i)]

theorem partialTranspose_add (P Q : Matrix (A × B) (A × B) ℂ) :
    partialTranspose (P + Q) = partialTranspose P + partialTranspose Q := rfl

theorem partialTranspose_scale (t : ℝ) (P : Matrix (A × B) (A × B) ℂ) :
    partialTranspose (t • P) = t • partialTranspose P := rfl

omit [Fintype I] in
theorem positive_scalar_identity (t : ℝ) (ht : 0 < t) :
    (t • (1 : Matrix I I ℂ)).PosDef := by
  have he : t • (1 : Matrix I I ℂ) = Matrix.diagonal (fun _ => (t : ℂ)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.real_smul]
    split <;> simp
  rw [he]
  exact Matrix.PosDef.diagonal fun _ => Complex.pos_iff.mpr ⟨ht, rfl⟩

theorem witness_strictify [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {ρ W : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    (hΓ : (partialTranspose ρ).PosSemidef) (hW : tracePair W ρ < 0) :
    ∃ R : Matrix (A × B) (A × B) ℂ, R.PosDef ∧ (partialTranspose R).PosDef ∧ tracePair W R < 0 := by
  let S : Set ℝ := {t | tracePair W (ρ + t • 1) < 0}
  have hS : IsOpen S := by
    have hc : Continuous (fun t : ℝ => tracePair W (ρ + t • 1)) := by unfold tracePair; fun_prop
    exact isOpen_lt hc continuous_const
  have h0 : (0 : ℝ) ∈ S := by simpa [S] using hW
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hS 0 h0
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have htS : t ∈ S := hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hε)
  have htP : (t • (1 : Matrix (A × B) (A × B) ℂ)).PosDef := positive_scalar_identity t ht
  refine ⟨ρ+t•1, Matrix.PosDef.posSemidef_add hρ htP, ?_, htS⟩
  rw [partialTranspose_add, partialTranspose_scale, partialTranspose_one]
  exact Matrix.PosDef.posSemidef_add hΓ htP

/-- A square Gram factor which is a basis of vectors and diagonalizes
the original quadratic witness in those coordinates. -/
theorem witness_ensemble {ρ W : Matrix I I ℂ} (hρ : ρ.PosDef) (hW : W.IsHermitian) :
    ∃ (X : Matrix I I ℂ) (p : I → ℝ), IsUnit X.det ∧ X * Xᴴ = ρ ∧
      Xᴴ * W * X = Matrix.diagonal (fun i => (p i : ℂ)) ∧ ∑ i,p i = tracePair W ρ := by
  obtain ⟨G,hG⟩ := posSemidef_has_gram hρ.posSemidef
  have hd : G.det ≠ 0 := by
    have he := (hρ.posSemidef.posDef_iff_det_ne_zero).mp hρ
    rw [← hG, Matrix.det_mul] at he
    exact fun h => he (by simp [h])
  let H := Gᴴ * W * G
  have hH : (H : Matrix I I ℂ).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul G hW
  let U := hH.eigenvectorUnitary
  let V : Matrix I I ℂ := U
  let X := G * V
  let p := hH.eigenvalues
  have hu : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp (Unitary.isUnit_coe (U := U))
  have hXdet : IsUnit X.det := by
    rw [show X = G*V from rfl, Matrix.det_mul]
    exact (isUnit_iff_ne_zero.mpr hd).mul hu
  have hVU : V * Vᴴ = 1 := Unitary.coe_mul_star_self U
  have hXX : X * Xᴴ = ρ := by
    rw [show X = G*V from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc V Vᴴ Gᴴ,hVU,one_mul,hG]
  have hDiag : Vᴴ * H * V = Matrix.diagonal (fun i => (p i : ℂ)) := by
    change Vᴴ * H * V = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    simpa only [V,U,p,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hXXW : Xᴴ * W * X = Matrix.diagonal (fun i => (p i : ℂ)) := by
    rw [show X = G*V from rfl, Matrix.conjTranspose_mul]
    simpa only [H, Matrix.mul_assoc] using hDiag
  have ht : (Matrix.diagonal (fun i => (p i : ℂ))).trace = H.trace := by
    rw [← hDiag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVU, one_mul]
  have hHρ : H.trace = (W * ρ).trace := by
    unfold H
    rw [Matrix.trace_mul_comm (Gᴴ * W) G, ← Matrix.mul_assoc, hG, Matrix.trace_mul_comm]
  refine ⟨X,p,hXdet,hXX,hXXW,?_⟩
  rw [hHρ] at ht
  have hh := congrArg Complex.re ht
  simpa only [Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re, tracePair] using hh

end
end PPT.Concrete


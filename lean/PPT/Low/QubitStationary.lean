import PPT.Low.QubitVariation
import PPT.Low.ReciprocalMin

/-! A trace minimum makes the two marginal quadratic forms invariant on every
orthonormal two-dimensional basis. -/
namespace PPT.Low
open Matrix
open scoped BigOperators Kronecker ComplexConjugate

noncomputable section

def pGet (side : Bool) (p : FilterParam × FilterParam) : FilterParam := if side then p.2 else p.1

def pChange (side : Bool) (p : FilterParam × FilterParam) (q : FilterParam) : FilterParam × FilterParam :=
  if side then (p.1,q) else (q,p.2)

def inputFilter (p : FilterParam × FilterParam) : PairMat := triangular p.1 ⊗ₖ triangular p.2

def rotatedFilter (side : Bool) (p : FilterParam × FilterParam) (U : QubitMat) : PairMat :=
  atSide side Uᴴ * inputFilter p

def filtered (A : PairMat) (p : FilterParam × FilterParam) : PairMat :=
  inputFilter p * A * (inputFilter p)ᴴ

def rotated (A : PairMat) (side : Bool) (p : FilterParam × FilterParam) (U : QubitMat) : PairMat :=
  rotatedFilter side p U * A * (rotatedFilter side p U)ᴴ

def mass (A : PairMat) (side j : Bool) : ℝ :=
  ∑ i, if getSide side i=j then (A i i).re else 0

theorem nonnegative_diagonal_of_congruence (A : PairMat) (hA : QuadraticNonneg A) (W : PairMat)
    (i : QubitPair) : 0 ≤ ((W*A*Wᴴ) i i).re := by
  have t := hA (fun j => star (W i j))
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  simp only [star_star] at t
  rw [Finset.sum_comm]
  exact t

theorem rotated_mass_nonnegative (A : PairMat) (hA : QuadraticNonneg A) (side j : Bool)
    (p : FilterParam × FilterParam) (U : QubitMat) : 0 ≤ mass (rotated A side p U) side j := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact nonnegative_diagonal_of_congruence A hA _ _
  · exact le_refl _

theorem diagonal_cost (A : PairMat) (side : Bool) (t : ℝ) :
    (Matrix.trace (A*atSide side (reciprocalDiag t))).re =
      mass A side false*t + mass A side true/t := by
  rw [reciprocalDiag,atSide_diag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
     Fintype.sum_prod_type, Fintype.sum_bool, mass]
  cases side <;> simp only [getSide,reciprocal,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,add_zero,
    zero_add,div_eq_mul_inv] <;> ring

theorem rotatedFilter_factor (side : Bool) (p : FilterParam × FilterParam) (U : QubitMat) :
    rotatedFilter side p U = if side then triangular p.1 ⊗ₖ (Uᴴ*triangular p.2)
      else (Uᴴ*triangular p.1) ⊗ₖ triangular p.2 := by
  cases side
  · change (Uᴴ ⊗ₖ (1:QubitMat)) * (triangular p.1 ⊗ₖ triangular p.2) =
      (Uᴴ*triangular p.1) ⊗ₖ triangular p.2
    rw [← Matrix.mul_kronecker_mul,one_mul]
  · change ((1:QubitMat) ⊗ₖ Uᴴ) * (triangular p.1 ⊗ₖ triangular p.2) =
      triangular p.1 ⊗ₖ (Uᴴ*triangular p.2)
    rw [← Matrix.mul_kronecker_mul,one_mul]

theorem score_variation_matrix (side : Bool) {p : FilterParam × FilterParam} (h₁ : detOne p.1)
    (h₂ : detOne p.2) {U : QubitMat} (hU : QUnitary U) {t : ℝ} (ht : 0<t) :
    let q := pChange side p (readParam (varied (pGet side p) U t))
    paramMatrix q.1 ⊗ₖ paramMatrix q.2 = (rotatedFilter side p U)ᴴ *
      atSide side (reciprocalDiag t) * (rotatedFilter side p U) := by
  dsimp
  rw [rotatedFilter_factor]
  cases side
  · change paramMatrix (readParam (varied p.1 U t)) ⊗ₖ paramMatrix p.2 =
      ((Uᴴ*triangular p.1) ⊗ₖ triangular p.2)ᴴ * (reciprocalDiag t ⊗ₖ (1:QubitMat)) *
        ((Uᴴ*triangular p.1) ⊗ₖ triangular p.2)
    rw [(admissible_variation h₁ hU ht).2,← triangular_gram h₂,
      Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one]
    rfl
  · change paramMatrix p.1 ⊗ₖ paramMatrix (readParam (varied p.2 U t)) =
      (triangular p.1 ⊗ₖ (Uᴴ*triangular p.2))ᴴ * ((1:QubitMat) ⊗ₖ reciprocalDiag t) *
        (triangular p.1 ⊗ₖ (Uᴴ*triangular p.2))
    rw [(admissible_variation h₂ hU ht).2,← triangular_gram h₁,
      Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,mul_one]
    rfl

theorem score_variation (A : PairMat) (side : Bool) {p : FilterParam × FilterParam} (h₁ : detOne p.1)
    (h₂ : detOne p.2) {U : QubitMat} (hU : QUnitary U) {t : ℝ} (ht : 0<t) :
    score A (pChange side p (readParam (varied (pGet side p) U t))) =
      mass (rotated A side p U) side false * t + mass (rotated A side p U) side true/t := by
  unfold score
  rw [score_variation_matrix side h₁ h₂ hU ht, ← diagonal_cost]
  unfold rotated
  apply congrArg Complex.re
  let C := rotatedFilter side p U
  let D := atSide side (reciprocalDiag t)
  change Matrix.trace (A*(Cᴴ*D*C)) = Matrix.trace (C*A*Cᴴ*D)
  rw [show A*(Cᴴ*D*C) = ((A*Cᴴ)*D)*C by simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
  rw [show C*(A*Cᴴ*D) = C*A*Cᴴ*D by simp [Matrix.mul_assoc]]

theorem reciprocal_one : reciprocalDiag 1=(1:QubitMat) := by
  ext i j
  cases i <;> cases j <;> simp [reciprocalDiag, reciprocal, Matrix.diagonal]

theorem varied_at_one {p : FilterParam} (hp : detOne p) {U : QubitMat} (hU : QUnitary U) :
    varied p U 1=paramMatrix p := by
  rw [varied,reciprocal_one,mul_one,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,hU.1,one_mul,triangular_gram hp]

theorem score_one_variation {A : PairMat} (side : Bool) {p : FilterParam × FilterParam} (h₁ : detOne p.1)
    (h₂ : detOne p.2) {U : QubitMat} (hU : QUnitary U) :
    score A p = mass (rotated A side p U) side false + mass (rotated A side p U) side true := by
  have E := score_variation A side h₁ h₂ hU (t:=1) (by norm_num)
  rw [mul_one,div_one] at E
  rw [← E]
  unfold score
  cases side
  · change _ = (Matrix.trace (A*(paramMatrix (readParam (varied p.1 U 1)) ⊗ₖ paramMatrix p.2))).re
    rw [read_after_param _ (varied_ct ..),varied_at_one h₁ hU]
  · change _ = (Matrix.trace (A*(paramMatrix p.1 ⊗ₖ paramMatrix (readParam (varied p.2 U 1))))).re
    rw [read_after_param _ (varied_ct ..),varied_at_one h₂ hU]

theorem min_gives_equal_masses (A : PairMat) (hA : QuadraticNonneg A) (side : Bool)
    {p : FilterParam × FilterParam} (h₁ : detOne p.1) (h₂ : detOne p.2)
    (hm : ∀ q : FilterParam × FilterParam, detOne q.1 → detOne q.2 → score A p ≤ score A q)
    {U : QubitMat} (hU : QUnitary U) :
    mass (rotated A side p U) side false = mass (rotated A side p U) side true := by
  apply equal_of_reciprocal_min (rotated_mass_nonnegative A hA side false p U)
    (rotated_mass_nonnegative A hA side true p U)
  intro t ht
  rw [← score_one_variation side h₁ h₂ hU, ← score_variation A side h₁ h₂ hU ht]
  apply hm
  · cases side
    · exact (admissible_variation h₁ hU ht).1
    · exact h₁
  · cases side
    · exact h₂
    · exact (admissible_variation h₂ hU ht).1

end
end PPT.Low

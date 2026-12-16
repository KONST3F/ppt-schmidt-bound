import PPT.Low.QubitCost

/-! Determinant-one variations with reciprocal diagonal entries. -/
namespace PPT.Low
open Matrix
open scoped BigOperators Kronecker ComplexConjugate

noncomputable section

def reciprocal (t : ℝ) : Bool → ℂ := fun b => if b then (t⁻¹ : ℝ) else t

def reciprocalDiag (t : ℝ) : QubitMat := diagonal (reciprocal t)

def QUnitary (U : QubitMat) : Prop := U*Uᴴ=1 ∧ Uᴴ*U=1

theorem detTwo_one : detTwo (1:QubitMat)=1 := by rw [← mat_one,mat_det]; norm_num

theorem detTwo_ct (U : QubitMat) : detTwo Uᴴ = star (detTwo U) := by
  simp only [detTwo,Matrix.conjTranspose_apply,star_sub,star_mul]
  ring

theorem reciprocal_ct (t : ℝ) : (reciprocalDiag t)ᴴ=reciprocalDiag t := by
  ext i j
  cases i <;> cases j <;> simp [reciprocalDiag,reciprocal,Matrix.diagonal]

theorem reciprocal_det {t : ℝ} (ht : 0<t) : detTwo (reciprocalDiag t)=1 := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp [detTwo, reciprocalDiag, reciprocal, hn]

theorem reciprocal_diag_nonneg (t : ℝ) (ht : 0<t) (i : Bool) : 0 ≤ (reciprocal t i).re := by
  cases i
  · simpa only [reciprocal,Bool.false_eq_true,ite_false,Complex.ofReal_re] using ht.le
  · simpa only [reciprocal,ite_true,Complex.ofReal_re] using (inv_nonneg.mpr ht.le)

/-- Rotate a diagonal variation inside an admissible positive filter. -/
def varied (p : FilterParam) (U : QubitMat) (t : ℝ) : QubitMat :=
  (Uᴴ*triangular p)ᴴ * reciprocalDiag t * (Uᴴ*triangular p)

theorem varied_ct (p : FilterParam) (U : QubitMat) (t : ℝ) : (varied p U t)ᴴ=varied p U t := by
  simp only [varied, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    reciprocal_ct, Matrix.mul_assoc]

theorem varied_det {p : FilterParam} (hp : detOne p) {U : QubitMat}
    (hU : QUnitary U) {t : ℝ} (ht : 0<t) : detTwo (varied p U t)=1 := by
  have hdet := congrArg detTwo hU.1
  rw [detTwo_prod,detTwo_one] at hdet
  simp only [varied,detTwo_prod, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    detTwo_ct (triangular p),triangular_det hp,star_one,reciprocal_det ht,one_mul,mul_one,hdet]

theorem varied_diag (p : FilterParam) (U : QubitMat) {t : ℝ} (ht : 0<t) (i : Bool) :
    0 ≤ (varied p U t i i).re := by
  let C := Uᴴ*triangular p
  change 0 ≤ ((Cᴴ * diagonal (reciprocal t) * C) i i).re
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  have E : star (C j i)*reciprocal t j*C j i = (reciprocal t j)*((Complex.normSq (C j i) : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, ← Complex.star_def]
    ring
  rw [E,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (reciprocal_diag_nonneg _ ht _) (Complex.normSq_nonneg _)

theorem admissible_variation {p : FilterParam} (hp : detOne p) {U : QubitMat}
    (hU : QUnitary U) {t : ℝ} (ht : 0<t) :
    detOne (readParam (varied p U t)) ∧ paramMatrix (readParam (varied p U t)) = varied p U t :=
  ⟨read_det_one _ (varied_ct ..) (varied_det hp hU ht) (varied_diag p U ht false)
    (varied_diag p U ht true),read_after_param _ (varied_ct ..)⟩

/-- Tensoring with the identity on the untouched side. -/
def atSide (side : Bool) (C : QubitMat) : PairMat :=
  if side then (1:QubitMat) ⊗ₖ C else C ⊗ₖ (1:QubitMat)

def getSide (side : Bool) (p : QubitPair) : Bool := if side then p.2 else p.1

theorem atSide_ct (side : Bool) (C : QubitMat) : (atSide side C)ᴴ=atSide side Cᴴ := by
  cases side <;> simp [atSide,Matrix.conjTranspose_kronecker]

theorem atSide_mul (side : Bool) (C D : QubitMat) : atSide side (C*D)=atSide side C*atSide side D := by
  cases side
  · convert Matrix.mul_kronecker_mul C D (1:QubitMat) 1 using 1
    · change (C*D) ⊗ₖ (1:QubitMat)=(C*D) ⊗ₖ (1*1:QubitMat)
      rw [one_mul]
    · rfl
  · convert Matrix.mul_kronecker_mul (1:QubitMat) 1 C D using 1
    · change (1:QubitMat) ⊗ₖ (C*D)=(1*1:QubitMat) ⊗ₖ (C*D)
      rw [one_mul]
    · rfl

theorem atSide_one (side : Bool) : atSide side (1:QubitMat) = 1 := by
  cases side <;> exact Matrix.one_kronecker_one

theorem atSide_diag (side : Bool) (a : Bool → ℂ) :
    atSide side (diagonal a) = diagonal (fun p => a (getSide side p)) := by
  have E : (1:QubitMat) = diagonal (fun _ => 1) := Matrix.diagonal_one.symm
  cases side
  · change diagonal a ⊗ₖ (1:QubitMat) = _
    rw [E, Matrix.diagonal_kronecker_diagonal]
    simp [getSide]
  · change (1:QubitMat) ⊗ₖ diagonal a = _
    rw [E, Matrix.diagonal_kronecker_diagonal]
    simp [getSide]

end
end PPT.Low

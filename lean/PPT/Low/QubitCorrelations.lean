import PPT.Low.QubitSVD
import PPT.Low.QubitThirdAxis

/-! Simultaneous local-unitary diagonalization of the real two-qubit
Pauli-correlation matrix. -/
namespace PPT.Low
open Matrix
open scoped BigOperators Kronecker ComplexConjugate

noncomputable section

def basisAxis (i : Fin 3) : RAxis := fun j => if i=j then 1 else 0

def spinBasis (i : Fin 3) : QubitMat := spin (basisAxis i)

def expect (A : PairMat) (X Y : QubitMat) : ℂ := Matrix.trace (A*(X ⊗ₖ Y))

def realCorr (A : PairMat) : RMatrix (Fin 3) := fun i j => (expect A (spinBasis i) (spinBasis j)).re

theorem spinX_eq : spinBasis 0=spinX := by ext i j; cases i <;> cases j <;> simp [spinBasis,basisAxis,spin,spinX,mat]
theorem spinY_eq : spinBasis 1=spinY := by ext i j; cases i <;> cases j <;> simp [spinBasis,basisAxis,spin,spinY,mat]
theorem spinZ_eq : spinBasis 2=spinZ := by ext i j; cases i <;> cases j <;> simp [spinBasis,basisAxis,spin,spinZ,mat]

theorem spin_expand (a : RAxis) : spin a = ∑ i, (a i : ℂ) • spinBasis i := by
  ext r s
  rw [Fin.sum_univ_three,spinX_eq,spinY_eq,spinZ_eq]
  cases r <;> cases s <;> simp [spin,spinX,spinY,spinZ,mat,sub_eq_add_neg,mul_comm]

theorem expect_is_real (A : PairMat) (hA : Aᴴ=A) {X Y : QubitMat} (hX : Xᴴ=X) (hY : Yᴴ=Y) :
    ((expect A X Y).re : ℂ) = expect A X Y := by
  have E : star (expect A X Y) = expect A X Y := by
    unfold expect
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,hA,hX,hY,
      Matrix.trace_mul_comm]
  apply Complex.ext (Complex.ofReal_re _)
  rw [Complex.ofReal_im,eq_comm]
  exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using E)

theorem spin_expect (A : PairMat) (hA : Aᴴ=A) (a b : RAxis) :
    expect A (spin a) (spin b) = ((∑ i, ∑ j, a i*realCorr A i j*b j : ℝ):ℂ) := by
  have E (i j : Fin 3) : ((realCorr A i j : ℝ):ℂ) = expect A (spinBasis i) (spinBasis j) :=
    expect_is_real A hA (spin_ct _) (spin_ct _)
  simp only [Fin.sum_univ_three,Complex.ofReal_add,Complex.ofReal_mul,E,expect]
  rw [spin_expand a,spin_expand b,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Matrix.add_kronecker,Matrix.kronecker_add,Matrix.smul_kronecker,Matrix.kronecker_smul,
    Matrix.mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  ring

def localRotate (A : PairMat) (U V : QubitMat) : PairMat := (Uᴴ ⊗ₖ Vᴴ)*A*(U ⊗ₖ V)

theorem rotate_expect (A : PairMat) (U V X Y : QubitMat) :
    expect (localRotate A U V) X Y = expect A (U*X*Uᴴ) (V*Y*Vᴴ) := by
  unfold expect localRotate
  rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]
  let C : PairMat := Uᴴ ⊗ₖ Vᴴ
  let D : PairMat := U ⊗ₖ V
  let E : PairMat := X ⊗ₖ Y
  change Matrix.trace (C*A*D*E) = Matrix.trace (A*(D*E*C))
  rw [show C*A*D*E=C*(A*D*E) by simp [Matrix.mul_assoc],Matrix.trace_mul_comm C]
  simp [Matrix.mul_assoc]

private theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

theorem axis_col_dot {W : RMatrix (Fin 3)} (hW : OrthogonalReal W) (i j : Fin 3) :
    axisDot (Wᵀ i) (Wᵀ j) = if i=j then 1 else 0 := by
  have E := congrFun (congrFun hW.1 i) j
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,Matrix.one_apply,
    axisDot,add_assoc] using E

theorem real_frame_spin {W : RMatrix (Fin 3)} (hW : OrthogonalReal W) :
    ∃ U : QubitMat, QUnitary U ∧ ∀ i : Fin 3,
      spin (Wᵀ i) = U*spinBasis i*Uᴴ ∨ spin (Wᵀ i) = -(U*spinBasis i*Uᴴ) := by
  have nrm (i : Fin 3) : axisDot (Wᵀ i) (Wᵀ i)=1 := by rw [axis_col_dot hW,ite_eq_left rfl]
  have orth (i j : Fin 3) (hn : i≠j) : axisDot (Wᵀ i) (Wᵀ j)=0 := by rw [axis_col_dot hW,ite_eq_right hn]
  obtain ⟨U,hU,hZ,hX,hY⟩ := three_axis_unitary (nrm 2) (nrm 0) (nrm 1)
    (orth 2 0 (by decide)) (orth 1 2 (by decide)) (orth 1 0 (by decide))
  refine ⟨U,hU,?_⟩
  intro j
  rcases fin3_cases j with rfl|rfl|rfl
  · left
    rw [spinX_eq,←hX,outFrame hU]
  · rw [spinY_eq]
    rcases hY with hY|hY
    · left
      rw [←hY,outFrame hU]
    · right
      have E := congrArg (fun M : QubitMat => U*M*Uᴴ) hY
      rwa [outFrame hU,Matrix.mul_neg,Matrix.neg_mul] at E
  · left
    rw [spinZ_eq,←hZ,outFrame hU]

theorem expect_neg_left (A : PairMat) (X Y : QubitMat) : expect A (-X) Y = -expect A X Y := by
  unfold expect
  rw [show ((-X) ⊗ₖ Y) = -(X ⊗ₖ Y) by ext; simp, Matrix.mul_neg, Matrix.trace_neg]

theorem expect_neg_right (A : PairMat) (X Y : QubitMat) : expect A X (-Y) = -expect A X Y := by
  unfold expect
  rw [show (X ⊗ₖ (-Y)) = -(X ⊗ₖ Y) by ext; simp, Matrix.mul_neg, Matrix.trace_neg]

set_option maxHeartbeats 600000 in
theorem locals_diagonalize_spin_corr (A : PairMat) (hA : Aᴴ=A) :
    ∃ U V : QubitMat, QUnitary U ∧ QUnitary V ∧ ∀ i j : Fin 3, i≠j →
      expect (localRotate A U V) (spinBasis i) (spinBasis j)=0 := by
  obtain ⟨L,R,hL,hR,d,hd⟩ := real_svd (realCorr A)
  obtain ⟨U,hU,eU⟩ := real_frame_spin hL
  obtain ⟨V,hV,eV⟩ := real_frame_spin hR
  refine ⟨U,V,hU,hV,?_⟩
  intro i j hij
  have hD (A0 : RMatrix (Fin 3)) : ((Lᵀ*A0)*R) i j =
      ∑ k, ∑ l, (Lᵀ i k)*A0 k l*(Rᵀ j l) := by
    simp only [Matrix.mul_apply,Finset.sum_mul,Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have he : expect A (spin (Lᵀ i)) (spin (Rᵀ j))=0 := by
    rw [spin_expect A hA,← hD _ ,hd,Matrix.diagonal_apply_ne _ hij,Complex.ofReal_zero]
  rw [rotate_expect]
  rcases eU i with ex|ex <;> rcases eV j with ey|ey <;>
    rw [ex,ey] at he <;>
    simpa [expect_neg_right,expect_neg_left] using he

end
end PPT.Low

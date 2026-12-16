import PPT.Low.QubitCorrelations
import PPT.Low.Pauli
import PPT.Concrete.Filters

/-! Resolving ordinary trace expectations to the verified Bell algebra. -/
namespace PPT.Low
open Matrix
open scoped BigOperators Kronecker ComplexOrder ComplexConjugate

noncomputable section

def fullSpin (j : Fin 4) : QubitMat := if j=0 then 1 else if j=1 then spinX else
  if j=2 then spinY else spinZ

@[simp] theorem fullSpin_zero : fullSpin 0=1 := rfl
@[simp] theorem fullSpin_one : fullSpin 1=spinBasis 0 := by rw [spinX_eq]; rfl
@[simp] theorem fullSpin_two : fullSpin 2=spinBasis 1 := by rw [spinY_eq]; rfl
@[simp] theorem fullSpin_three : fullSpin 3=spinBasis 2 := by rw [spinZ_eq]; rfl

private theorem fin4_cases' (j : Fin 4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega

set_option linter.unusedTactic false in
theorem expect_fullSpin (A : PairMat) (j k : Fin 4) :
    expect A (fullSpin j) (fullSpin k) = correlation Complex.I A j k := by
  rcases fin4_cases' j with rfl|rfl|rfl|rfl <;> rcases fin4_cases' k with rfl|rfl|rfl|rfl <;>
    simp [expect,fullSpin,spinX,spinY,spinZ,mat,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      Matrix.one_apply,Fintype.sum_prod_type,correlation,pauliRead]
  all_goals (ring_nf <;> rw [Complex.I_sq] <;> ring)

theorem expect_one_right (A : PairMat) (X : QubitMat) :
    expect A X 1 = Matrix.trace (reduceQubit false A*X) := by
  simp [expect,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.one_apply,
    Fintype.sum_prod_type,reduceQubit,putSide]
  ring

theorem expect_one_left (A : PairMat) (X : QubitMat) :
    expect A 1 X = Matrix.trace (reduceQubit true A*X) := by
  simp [expect,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.one_apply,
    Fintype.sum_prod_type,reduceQubit,putSide]
  ring

theorem spinBasis_trace (i : Fin 3) : (spinBasis i).trace=0 := by
  unfold spinBasis
  simp [spin,mat,Matrix.trace,Matrix.diag_apply]

private theorem trace_scalar_mul (a : ℂ) (X : QubitMat) : (scalar Bool a*X).trace = a*X.trace := by
  rw [Matrix.scalar_apply]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,mul_add]

set_option maxHeartbeats 650000 in
theorem rotated_diagonal_full_corr (A : PairMat) (U V : QubitMat) (hU : QUnitary U) (hV : QUnitary V)
    (hL : ∃ z : ℂ, reduceQubit false A = scalar Bool z)
    (hR : ∃ z : ℂ, reduceQubit true A = scalar Bool z)
    (h : ∀ i j : Fin 3, i≠j → expect (localRotate A U V) (spinBasis i) (spinBasis j)=0) :
    ∀ j k : Fin 4, j≠k → correlation Complex.I (localRotate A U V) j k=0 := by
  obtain ⟨a₁,h₁⟩ := hL
  obtain ⟨a₂,h₂⟩ := hR
  have t (W : QubitMat) (hW : QUnitary W) (i : Fin 3) :
      (W*spinBasis i*Wᴴ).trace=0 := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hW.2,one_mul,spinBasis_trace]
  have L (i : Fin 3) : expect (localRotate A U V) (spinBasis i) 1=0 := by
    rw [rotate_expect,mul_one,hV.1,expect_one_right,h₁,trace_scalar_mul,t U hU,mul_zero]
  have R (i : Fin 3) : expect (localRotate A U V) 1 (spinBasis i)=0 := by
    rw [rotate_expect,mul_one,hU.1,expect_one_left,h₂,trace_scalar_mul,t V hV,mul_zero]
  have full_succ (i : Fin 3) : fullSpin i.succ=spinBasis i := by
    have H : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases H with rfl|rfl|rfl
    · exact fullSpin_one
    · exact fullSpin_two
    · exact fullSpin_three
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · intro hn
      exact False.elim (hn rfl)
    · intro _
      rw [← expect_fullSpin,fullSpin_zero,full_succ]
      exact R l
  · intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · intro _
      rw [← expect_fullSpin,fullSpin_zero,full_succ]
      exact L i
    · intro hn
      rw [← expect_fullSpin,full_succ,full_succ]
      exact h i l (fun e => hn (congrArg Fin.succ e))

def concreteBell : BellScalars ℂ where
  imaginary := Complex.I
  sq_imaginary := by simpa only [pow_two] using Complex.I_sq
  bar_imaginary := Complex.conj_I
  cone_sqrt := by
    intro a h
    have H := (PPT.Concrete.cone_complex_iff a).mp h
    refine ⟨(Real.sqrt a.re : ℂ),?_⟩
    rw [← PPT.Trace.sq, PPT.Concrete.square_complex, Complex.normSq_ofReal, ← pow_two,Real.sq_sqrt H.2]
    exact PPT.Concrete.complex_of_real_im_zero H.1
  order_real := by
    intro a ha
    have im : a.im=0 := Complex.conj_eq_iff_im.mp ha
    rcases le_total 0 a.re with h|h
    · exact Or.inl ⟨im,h⟩
    · exact Or.inr ⟨by simp [im],by simpa using neg_nonneg.mpr h⟩

theorem locally_balanced_ppt_separable (A : PairMat) (hA : Aᴴ=A)
    (hL : ∃ z : ℂ, reduceQubit false A = scalar Bool z)
    (hR : ∃ z : ℂ, reduceQubit true A = scalar Bool z) :
    ∃ U V : QubitMat, QUnitary U ∧ QUnitary V ∧ (PPT.IsPPT (localRotate A U V) →
      PPT.Separable (localRotate A U V)) := by
  obtain ⟨U,V,hU,hV,h⟩ := locals_diagonalize_spin_corr A hA
  exact ⟨U,V,hU,hV,fun hp => separable_of_diagonal_correlation concreteBell hp
    (rotated_diagonal_full_corr A U V hU hV hL hR h)⟩

end
end PPT.Low

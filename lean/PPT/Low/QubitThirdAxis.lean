import PPT.Low.QubitSpin

/-! Extending the unitary two-axis realization to a three-axis frame.
Orientation reversal appears as the sign of the unused Pauli matrix. -/
namespace PPT.Low
open Matrix

noncomputable section

def inFrame (U M : QubitMat) : QubitMat := Uᴴ*M*U

theorem inFrame_mul {U : QubitMat} (h : QUnitary U) (A B : QubitMat) :
    inFrame U (A*B) = inFrame U A*inFrame U B := by
  unfold inFrame
  symm
  calc
    Uᴴ*A*U*(Uᴴ*B*U) = (Uᴴ*A)*(U*Uᴴ)*(B*U) := by simp [Matrix.mul_assoc]
    _ = Uᴴ*(A*B)*U := by rw [h.1,mul_one]; simp [Matrix.mul_assoc]

theorem inFrame_one {U : QubitMat} (h : QUnitary U) : inFrame U 1=1 := by
  unfold inFrame
  rw [mul_one]
  exact h.2

theorem inFrame_neg (U A : QubitMat) : inFrame U (-A) = -(inFrame U A) := by simp [inFrame]

theorem outFrame {U : QubitMat} (h : QUnitary U) (M : QubitMat) : U*inFrame U M*Uᴴ=M := by
  unfold inFrame
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.1,one_mul]
  rw [Matrix.mul_assoc,h.1,mul_one]

theorem two_axis_perpendicular (B : QubitMat)
    (hz : B*spinZ = -(spinZ*B)) (hx : B*spinX = -(spinX*B)) (hs : B*B=1) :
    B=spinY ∨ B= -spinY := by
  let a := B false false
  let b := B false true
  let c := B true false
  let d := B true true
  have Bm : B=mat a b c d := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [Bm,spinZ,mat_mul,mat_mul] at hz
  rw [Bm,spinX,mat_mul,mat_mul] at hx
  rw [Bm,mat_mul,← mat_one] at hs
  have A : a=0 := by
    have E := congrFun (congrFun hz false) false
    simp only [mat,ite_false,Bool.false_eq_true,Matrix.neg_apply,mul_one,mul_zero,add_zero] at E
    linear_combination E/2
  have D : d=0 := by
    have E := congrFun (congrFun hz true) true
    simp only [mat,ite_true,Matrix.neg_apply,neg_mul,one_mul,
      mul_neg,mul_one,mul_zero,zero_mul,zero_add,neg_neg] at E
    linear_combination -E/2
  have C : c= -b := by
    have E := congrFun (congrFun hx false) false
    simp [mat] at E
    linear_combination E
  have E := congrFun (congrFun hs false) false
  simp [mat,A,C] at E
  have B2 : b^2=Complex.I^2 := by rw [Complex.I_sq]; linear_combination -E
  have F : (b-Complex.I)*(b+Complex.I)=0 := by linear_combination B2
  rw [Bm,A,D,C]
  rcases mul_eq_zero.mp F with f|f
  · have g : b=Complex.I := sub_eq_zero.mp f
    right
    rw [g,spinY]
    ext i j
    cases i <;> cases j <;> simp [mat]
  · have g : b = -Complex.I := eq_neg_of_add_eq_zero_left f
    left
    rw [g,spinY,neg_neg]

theorem three_axis_unitary {a b c : RAxis} (ha : axisDot a a=1) (hb : axisDot b b=1)
    (hc : axisDot c c=1) (hab : axisDot a b=0) (hca : axisDot c a=0) (hcb : axisDot c b=0) :
    ∃ U : QubitMat, QUnitary U ∧ inFrame U (spin a)=spinZ ∧ inFrame U (spin b)=spinX ∧
      (inFrame U (spin c)=spinY ∨ inFrame U (spin c)= -spinY) := by
  obtain ⟨U,hU,hZ,hX⟩ := two_axis_unitary ha hb hab
  change inFrame U (spin a)=spinZ at hZ
  change inFrame U (spin b)=spinX at hX
  refine ⟨U,hU,hZ,hX,two_axis_perpendicular _ ?_ ?_ ?_⟩
  · rw [← hZ,← inFrame_mul hU,spin_ortho hca,inFrame_neg,inFrame_mul hU]
  · rw [← hX,← inFrame_mul hU,spin_ortho hcb,inFrame_neg,inFrame_mul hU]
  · rw [← inFrame_mul hU,spin_square hc,inFrame_one hU]

end
end PPT.Low

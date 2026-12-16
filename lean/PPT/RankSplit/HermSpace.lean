import PPT.Concrete.PositiveStable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Real geometry of Hermitian matrices, with rank computed from a real-linear
coordinate decomposition rather than assumed dimension formulas. -/
namespace PPT.RankSplit
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

abbrev CMat (n : Type*) := Matrix n n ℂ

def hermSpace (n : Type*) : Submodule ℝ (CMat n) where
  carrier := {A | Aᴴ=A}
  zero_mem' := Matrix.conjTranspose_zero
  add_mem' ha hb := by
    change (_+_)ᴴ=_+_
    rw [Matrix.conjTranspose_add,ha,hb]
  smul_mem' r A ha := by
    change (r • A)ᴴ = r • A
    rw [Matrix.conjTranspose_smul,star_trivial,ha]

abbrev Herm (n : Type*) := ↥(hermSpace n)

theorem herm_value {n : Type*} (A : Herm n) : (A.val)ᴴ=A.val := A.property

def symPart {n : Type*} (A : CMat n) : CMat n := ((1/2:ℂ)) • (A+Aᴴ)
def altPart {n : Type*} (A : CMat n) : CMat n := (-Complex.I/2) • (A-Aᴴ)

theorem symPart_ct {n : Type*} (A : CMat n) : (symPart A)ᴴ=symPart A := by
  simp [symPart,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,add_comm]

theorem altPart_ct {n : Type*} (A : CMat n) : (altPart A)ᴴ=altPart A := by
  rw [altPart,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose]
  have i : star Complex.I = -Complex.I := Complex.conj_I
  simp only [star_div₀,star_neg,i,neg_neg,star_ofNat]
  rw [← neg_sub A,smul_neg,← neg_smul,neg_div]

theorem parts_add {n : Type*} (A B : CMat n) :
    symPart (A+B)=symPart A+symPart B ∧ altPart (A+B)=altPart A+altPart B := by
  constructor <;> ext i j <;> simp [symPart,altPart,Matrix.conjTranspose_add] <;> ring

theorem parts_smul {n : Type*} (a : ℝ) (A : CMat n) :
    symPart (a • A)=a • symPart A ∧ altPart (a • A)=a • altPart A := by
  constructor <;> ext i j <;>
    simp [symPart,altPart,Matrix.conjTranspose_smul,Complex.real_smul] <;> ring

def hermCoords {n : Type*} : CMat n ≃ₗ[ℝ] Herm n × Herm n where
  toFun A := (⟨symPart A,symPart_ct A⟩,⟨altPart A,altPart_ct A⟩)
  invFun A := A.1.val + Complex.I • A.2.val
  left_inv A := by
    ext i j
    simp only [symPart,altPart,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    linear_combination -(A i j - Aᴴ i j)/2 * Complex.I_sq
  right_inv := by
    rintro ⟨A,B⟩
    have IA : star Complex.I = -Complex.I := Complex.conj_I
    have E : (A.val + Complex.I • B.val)ᴴ = A.val + (-Complex.I) • B.val := by
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,herm_value,herm_value,IA]
    apply Prod.ext
    · apply Subtype.ext
      change symPart (A.val+Complex.I • B.val)=A.val
      rw [symPart,E]
      ext i j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    · apply Subtype.ext
      change altPart (A.val+Complex.I • B.val)=B.val
      rw [altPart,E]
      ext i j
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      linear_combination -(B.val i j) * Complex.I_sq
  map_add' A B := Prod.ext (Subtype.ext (parts_add A B).1) (Subtype.ext (parts_add A B).2)
  map_smul' a A := Prod.ext (Subtype.ext (parts_smul a A).1) (Subtype.ext (parts_smul a A).2)

theorem real_cc_finrank (n : Type*) [Fintype n] :
    Module.finrank ℝ (CMat n) = 2*(Fintype.card n)^2 := by
  rw [Module.finrank_matrix,Complex.finrank_real_complex]
  ring

theorem herm_finrank (n : Type*) [Fintype n] :
    Module.finrank ℝ (Herm n) = (Fintype.card n)^2 := by
  have E := (hermCoords (n:=n)).finrank_eq
  rw [real_cc_finrank,Module.finrank_prod] at E
  omega

end
end PPT.RankSplit

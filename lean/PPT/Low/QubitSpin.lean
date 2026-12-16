import PPT.Low.QubitMarginals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Hermitian Pauli realization of a real frame, with an explicit choice of
relative phase from its second axis. No SU(2) covering map is assumed. -/
namespace PPT.Low
open Matrix
open scoped BigOperators ComplexConjugate

noncomputable section

abbrev RAxis := Fin 3 → ℝ

def axisDot (a b : RAxis) : ℝ := a 0*b 0+a 1*b 1+a 2*b 2

def spinZ : QubitMat := mat 1 0 0 (-1)
def spinX : QubitMat := mat 0 1 1 0
def spinY : QubitMat := mat 0 (-Complex.I) Complex.I 0

def spin (a : RAxis) : QubitMat :=
  mat (a 2) ((a 0 : ℂ)-Complex.I*(a 1:ℂ)) ((a 0 : ℂ)+Complex.I*(a 1:ℂ)) (-(a 2 : ℂ))

theorem spin_ct (a : RAxis) : (spin a)ᴴ=spin a := by
  have J : star Complex.I = -Complex.I := Complex.conj_I
  simp [spin,mat_ct,star_add,star_mul,star_neg,J,sub_eq_add_neg,mul_comm]

theorem spin_anticommute (a b : RAxis) : spin a*spin b+spin b*spin a =
    scalar Bool ((2:ℂ)*(axisDot a b:ℂ)) := by
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    simp [spin,mat_mul,mat,Matrix.scalar_apply,Matrix.diagonal,axisDot,Matrix.add_apply,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_mul,Complex.ofReal_add] <;> ring

theorem spin_ortho {a b : RAxis} (h : axisDot a b=0) : spin a*spin b = -(spin b*spin a) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [h,Matrix.scalar_apply] using spin_anticommute a b

theorem spin_square {a : RAxis} (ha : axisDot a a=1) : spin a*spin a=1 := by
  have H := spin_anticommute a a
  ext i j
  have E := congrFun (congrFun H i) j
  have e : (spin a*spin a) i j + (spin a*spin a) i j = (1:QubitMat) i j + (1:QubitMat) i j := by
    cases i <;> cases j <;> simpa [ha,Matrix.scalar_apply,Matrix.diagonal,Matrix.one_apply,show (1:ℂ)+1=2 by norm_num] using E
  linear_combination e/2

/-- Inner product linear in the second coordinate. -/
def qubitInner (u v : Bool → ℂ) : ℂ := star u ⬝ᵥ v

theorem qubit_inner_move (A : QubitMat) (u v : Bool → ℂ) :
    qubitInner (A *ᵥ u) v = qubitInner u (Aᴴ *ᵥ v) := by
  rw [qubitInner,qubitInner,Matrix.star_mulVec,Matrix.dotProduct_mulVec]

theorem qubit_inner_flip (u v : Bool → ℂ) : qubitInner v u = star (qubitInner u v) := by
  simp [qubitInner,dotProduct,star_add,star_mul]

theorem qubit_inner_norm (u : Bool → ℂ) :
    qubitInner u u = ((Complex.normSq (u false)+Complex.normSq (u true) : ℝ):ℂ) := by
  simp only [qubitInner, dotProduct, Fintype.sum_bool,Pi.star_apply,Complex.ofReal_add]
  rw [Complex.star_def,mul_comm (conj (u false)),mul_comm (conj (u true)),
    Complex.mul_conj,Complex.mul_conj,add_comm]

theorem qubit_inner_right_scale (u v : Bool → ℂ) (z : ℂ) :
    qubitInner u (z • v) = z*qubitInner u v := by
  rw [qubitInner,qubitInner,dotProduct_smul]
  rfl

theorem qubit_inner_left_scale (u v : Bool → ℂ) (z : ℂ) :
    qubitInner (z • u) v = star z*qubitInner u v := by
  rw [qubit_inner_flip v,qubit_inner_right_scale,star_mul, ← qubit_inner_flip]
  ring

theorem qubit_unit_eigenvector {a : RAxis} (ha : axisDot a a=1) :
    ∃ u : Bool→ℂ, spin a *ᵥ u = u ∧ qubitInner u u=1 := by
  have hM : spin a+1 ≠ (0:QubitMat) := by
    intro H
    have E := congrArg (fun M : QubitMat => M false false + M true true) H
    simp [spin,mat,Matrix.add_apply] at E
    have E' : (2:ℂ)=0 := by linear_combination E
    norm_num at E'
  have hC : ∃ j k : Bool, (spin a+1) k j ≠ 0 := by
    by_contra! h
    apply hM
    ext i j
    exact h j i
  obtain ⟨j,k,hk⟩ := hC
  let v : Bool→ℂ := (spin a+1) *ᵥ Pi.single j 1
  have v_col (i : Bool) : v i = (spin a+1) i j := by
    unfold v
    rw [Matrix.mulVec_single_one]
    rfl
  have v_ne : v k≠0 := by rwa [v_col]
  have E : spin a *ᵥ v=v := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_add,mul_one,spin_square ha,add_comm]
  let r := Complex.normSq (v false)+Complex.normSq (v true)
  have hr : 0<r := by
    cases k
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr v_ne) (Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr v_ne)
  let s : ℂ := Real.sqrt r
  have hs : s≠0 := by unfold s; exact_mod_cast Real.sqrt_ne_zero'.mpr hr
  have sq : s^2= (r:ℂ) := by unfold s; exact_mod_cast Real.sq_sqrt hr.le
  have sb : star s=s := by simp [s]
  refine ⟨s⁻¹ • v, ?_, ?_⟩
  · rw [Matrix.mulVec_smul,E]
  · rw [qubit_inner_right_scale,qubit_inner_left_scale,star_inv₀,sb,qubit_inner_norm]
    change s⁻¹*(s⁻¹*(r:ℂ))=1
    rw [← sq]
    field_simp

/-- A unitary whose columns transform the first two axes into Z and X. -/
theorem two_axis_unitary {a b : RAxis} (ha : axisDot a a=1) (hb : axisDot b b=1)
    (hab : axisDot a b=0) : ∃ U : QubitMat, QUnitary U ∧ Uᴴ*spin a*U=spinZ ∧ Uᴴ*spin b*U=spinX := by
  obtain ⟨u,eu,nu⟩ := qubit_unit_eigenvector ha
  let v := spin b *ᵥ u
  have ev : spin a *ᵥ v = -v := by
    unfold v
    rw [Matrix.mulVec_mulVec,spin_ortho hab,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,eu]
  have sv : spin b *ᵥ v = u := by unfold v; rw [Matrix.mulVec_mulVec,spin_square hb,Matrix.one_mulVec]
  have nuv : qubitInner u v = 0 := by
    have H := qubit_inner_move (spin a) u v
    rw [eu,spin_ct,ev] at H
    have em : -v = (-1:ℂ) • v := by simp
    rw [em,qubit_inner_right_scale] at H
    linear_combination H/2
  have nvu := qubit_inner_flip u v
  rw [nuv,star_zero] at nvu
  have vn : qubitInner v v=1 := by
    have H := qubit_inner_move (spin b) u v
    rwa [spin_ct,sv,nu] at H
  let U : QubitMat := fun i j => if j then v i else u i
  have C (A : QubitMat) (i j : Bool) : (Uᴴ*A*U) i j =
      qubitInner (if i then v else u) (A *ᵥ (if j then v else u)) := by
    rw [Matrix.mul_assoc]
    cases i <;> cases j <;> rfl
  have hu : Uᴴ*U=1 := by
    ext i j
    have H := C (1:QubitMat) i j
    rw [Matrix.mul_one,Matrix.one_mulVec] at H
    rw [H]
    cases i <;> cases j <;> simp [nu,vn,nuv,nvu]
  refine ⟨U,⟨?_, hu⟩, ?_, ?_⟩
  · exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Bool)).mp hu
  · ext i j
    rw [C]
    have hn (w : Bool → ℂ) : qubitInner w (-v) = -qubitInner w v := by
      rw [show -v = (-1:ℂ) • v by simp, qubit_inner_right_scale,neg_one_mul]
    cases i <;> cases j <;> simp [spinZ,mat,eu,ev,nu,vn,nuv,nvu,hn]
  · ext i j
    rw [C]
    cases i <;> cases j <;> simp [spinX,mat,show spin b *ᵥ u=v from rfl,sv,nu,vn,nuv,nvu]

end
end PPT.Low

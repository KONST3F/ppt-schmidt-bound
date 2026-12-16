
import PPT.Concrete.MixedJets

/-! A quadrature phase and the two normalized mixed directions. -/

namespace PPT.Concrete

open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia
noncomputable section

variable {n m : ℕ}

namespace PencilCoeff

structure Data (m : ℕ) where
  a : ℂ
  v : Fin m → ℂ

def plus (u v : Data m) : Data m := ⟨u.a+v.a,fun i => u.v i+v.v i⟩
def minus (u v : Data m) : Data m := ⟨u.a-v.a,fun i => u.v i-v.v i⟩
def scaled (z : ℂ) (u : Data m) : Data m := ⟨z*u.a,fun i => z*u.v i⟩
def plain (Y : Fin m → CMat n) (u : Data m) := coeffMatrix Y u.a u.v
def q (Y : Fin m → CMat n) (u : Data m) := determinant_budget Y u.a u.v
def ip (Y : Fin m → CMat n) (u v : Data m) := budgetCross Y u.a u.v v.a v.v

theorem plain_affine (Y : Fin m → CMat n) (u v : Data m) (z : ℂ) :
    plain Y (plus u (scaled z v))=plain Y u+z • plain Y v :=
  coeffMatrix_affine Y u.a v.a z u.v v.v

theorem q_affine (Y : Fin m → CMat n) (u v : Data m) (z : ℂ) :
    q Y (plus u (scaled z v)) = q Y u+2*(ip Y u v*z).re+q Y v*Complex.normSq z :=
  budget_affine Y u.a v.a z u.v v.v

theorem plain_add (Y : Fin m → CMat n) (u v : Data m) :
    plain Y (plus u v)=plain Y u+plain Y v := by
  simpa only [one_mul,one_smul,plus,scaled] using plain_affine Y u v 1

theorem plain_sub (Y : Fin m → CMat n) (u v : Data m) :
    plain Y (minus u v)=plain Y u-plain Y v := by
  simpa only [neg_one_mul,neg_one_smul,sub_eq_add_neg,plus,minus,scaled] using plain_affine Y u v (-1)

theorem plain_scale (Y : Fin m → CMat n) (v : Data m) (z : ℂ) :
    plain Y (scaled z v)=z • plain Y v := by
  have H := plain_affine Y (⟨0,fun _ => 0⟩ : Data m) v z
  simpa [plus,scaled,plain,coeffMatrix,concreteComb_sum] using H

theorem q_scale (Y : Fin m → CMat n) (v : Data m) (z : ℂ) :
    q Y (scaled z v)=q Y v*Complex.normSq z := by
  have H := q_affine Y (⟨0,fun _ => 0⟩ : Data m) v z
  simpa only [q,plus,scaled,zero_add,ip,determinant_budget,budgetCross,Complex.normSq_zero,
    map_zero,zero_mul,add_zero,Finset.sum_const_zero,concreteComb_sum,
    zero_smul,Matrix.trace_zero,mul_zero,zero_div,Complex.zero_re] using H

theorem ip_affine (Y : Fin m → CMat n) (u v w : Data m) (z : ℂ) :
    ip Y u (plus v (scaled z w)) = ip Y u v+z*ip Y u w := by
  unfold ip budgetCross plus scaled
  change conj u.a*(v.a+z*w.a)+(∑ i, conj (u.v i)*(v.v i+z*w.v i))+
      (conj u.a*(concreteComb Y (fun i => v.v i+z*w.v i)).trace+
        conj (concreteComb Y u.v).trace*(v.a+z*w.a))/(n:ℂ)=_
  rw [concreteComb_affine,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  have hs : (∑ i, conj (u.v i)*(v.v i+z*w.v i)) =
      (∑ i, conj (u.v i)*v.v i)+z*(∑ i, conj (u.v i)*w.v i) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hs]
  ring

theorem ip_add (Y : Fin m → CMat n) (u v w : Data m) :
    ip Y u (plus v w)=ip Y u v+ip Y u w := by
  simpa only [one_mul,plus,scaled] using ip_affine Y u v w 1

theorem ip_sub (Y : Fin m → CMat n) (u v w : Data m) :
    ip Y u (minus v w)=ip Y u v-ip Y u w := by
  simpa only [neg_one_mul,sub_eq_add_neg,plus,minus,scaled] using ip_affine Y u v w (-1)

theorem ip_scale (Y : Fin m → CMat n) (u v : Data m) (z : ℂ) :
    ip Y u (scaled z v)=z*ip Y u v := by
  have H := ip_affine Y u (⟨0,fun _ => 0⟩ : Data m) v z
  simpa only [plus,scaled,ip,budgetCross,zero_add,mul_zero,Finset.sum_const_zero,
    concreteComb_sum,zero_smul,Matrix.trace_zero,add_zero,zero_div] using H

def base (θ : ℝ) : Data (m+1) :=
  ⟨(Real.cos θ:ℂ),fun i => ((Real.sin θ:ℂ)*Complex.I)*axis 0 i⟩
def turn (θ : ℝ) : Data (m+1) :=
  ⟨(Real.sin θ:ℂ)*Complex.I,fun i => (Real.cos θ:ℂ)*axis 0 i⟩
def tail (i : Fin m) : Data m := ⟨0,axis i⟩

theorem plain_base (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    plain Y (base θ)=circleMatrix (Y 0) θ := circleMatrix_eq Y θ

theorem plain_turn (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    plain Y (turn θ)=turningMatrix (Y 0) θ := turningMatrix_eq Y θ

theorem q_base (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    q Y (base θ)=1-circleTilt (Y 0) θ := circle_budget Y θ

theorem q_turn (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    q Y (turn θ)=1+circleTilt (Y 0) θ := turning_budget Y θ

theorem plain_tail (Y : Fin m → CMat n) (i : Fin m) :
    plain Y (tail i)=Y i := by
  simp only [plain,tail,coeffMatrix,zero_smul,zero_add,concreteComb_axis]

theorem q_tail (Y : Fin m → CMat n) (i : Fin m) : q Y (tail i)=1 := by
  rw [q,tail,budget_tail]
  simpa only [one_mul,Complex.normSq_one] using axis_norm i 1

theorem cross_base_turn (Y : Fin (m+1) → CMat n) (θ : ℝ) :
    ip Y (base θ) (turn θ) =
      (Real.cos θ^2:ℝ)*(Y 0).trace/(n:ℂ) +
        (Real.sin θ^2:ℝ)*conj (Y 0).trace/(n:ℂ) := by
  unfold ip base turn budgetCross
  rw [comboAxis,comboAxis,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  have h (c d : ℂ) : (∑ i : Fin (m+1), conj (c*axis 0 i)*(d*axis 0 i))=conj c*d := by
    classical
    rw [Finset.sum_eq_single 0]
    · simp [axis]
    · intro i hi hne
      simp [axis,hne]
    · simp
  rw [h]
  simp only [Complex.conj_ofReal,map_mul,Complex.conj_I,Complex.ofReal_pow]
  linear_combination (-((Real.sin θ:ℂ)^2)*conj (Y 0).trace/(n:ℂ))*Complex.I_mul_I

theorem phase_quadrature (z : ℂ) : ∃ e : ℂ, Complex.normSq e=1 ∧ (e*z).re=0 := by
  by_cases h : z=0
  · exact ⟨1,by simp [h]⟩
  · let e := Complex.I*conj z/(‖z‖:ℂ)
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
    refine ⟨e,?_,?_⟩
    · unfold e
      rw [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_I,one_mul,
        Complex.normSq_conj,← Complex.sq_norm,Complex.normSq_ofReal]
      simpa only [pow_two] using div_self (pow_ne_zero 2 hn)
    · have hq : e*z=Complex.I*(Complex.normSq z:ℂ)/(‖z‖:ℂ) := by
        unfold e
        rw [div_mul_eq_mul_div,mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,Complex.sq_norm]
      rw [hq,Complex.div_ofReal_re,Complex.mul_re]
      simp

end PencilCoeff
end
end PPT.Concrete


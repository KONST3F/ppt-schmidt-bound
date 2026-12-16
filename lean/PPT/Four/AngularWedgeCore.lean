import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! Exterior algebra calculations for disjoint interleaved angle pairs. -/
namespace PPT.Four.AngularWedgeCore

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open ExteriorAlgebra
open scoped BigOperators

noncomputable section

abbrev X (V : Type*) [AddCommGroup V] [Module ℝ V] := ExteriorAlgebra ℝ V

def pair (a b : V) : X V := ι ℝ a * ι ℝ b

theorem pair_as_multi (a b : V) : pair a b = ιMulti ℝ 2 ![a,b] := by
  rw [ιMulti_apply]
  simp [pair,List.ofFn_succ]

theorem pair_nil (a b : V) : pair a b * pair a b = 0 := by
  have swap : ι ℝ b * ι ℝ a = -(ι ℝ a * ι ℝ b) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap b a)
  unfold pair
  calc
    _ = ι ℝ a * (ι ℝ b * ι ℝ a) * ι ℝ b := by noncomm_ring
    _ = 0 := by rw [swap,mul_neg,←mul_assoc,ι_sq_zero,zero_mul,neg_zero,zero_mul]

theorem pair_commute (a b c d : V) : Commute (pair a b) (pair c d) := by
  rw [show pair a b = ιMulti ℝ 2 ![a,b] from pair_as_multi a b,
    show pair c d = ιMulti ℝ 2 ![c,d] from pair_as_multi c d]
  show _ = _
  rw [ιMulti_mul_ιMulti_anticomm]
  simp [show ((-1 : ℤˣ) ^ (2*2)) = 1 by decide]

theorem degree_one_pair_commute (u a b : V) : Commute (ι ℝ u) (pair a b) := by
  rw [pair_as_multi]
  show _ = _
  rw [ι_mul_ιMulti_anticomm]
  simp [show ((-1 : ℤˣ) ^ 2) = 1 by decide]

theorem pair_square_expand {A : Type*} [Ring A] (a b : A)
    (h : Commute a b) (ha : a*a=0) (hb : b*b=0) :
    (a+b)^2 = 2 • (a*b) := by
  rw [pow_two,add_mul,mul_add,mul_add,ha,hb,zero_add,add_zero,h.eq,two_nsmul]

theorem pair_cube_expand {A : Type*} [Ring A] (a b c : A)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (ha : a*a=0) (hb : b*b=0) (hc : c*c=0) :
    (a+b+c)^3 = 6 • (a*b*c) := by
  let S : Set A := {a,b,c}
  let K := Subring.closure S
  let hK : IsMulCommutative K := by
    apply Subring.isMulCommutative_closure
    intro i hi j hj _
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hac
    · exact hab.symm
    · exact Commute.refl _
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact Commute.refl _
  let : CommRing K := CommRing.mk hK.is_comm.comm
  let a' : K := ⟨a,Subring.subset_closure (by simp [S])⟩
  let b' : K := ⟨b,Subring.subset_closure (by simp [S])⟩
  let c' : K := ⟨c,Subring.subset_closure (by simp [S])⟩
  have ha' : a'^2 = 0 := by rw [pow_two]; exact Subtype.ext ha
  have hb' : b'^2 = 0 := by rw [pow_two]; exact Subtype.ext hb
  have hc' : c'^2 = 0 := by rw [pow_two]; exact Subtype.ext hc
  have h : (a'+b'+c')^3 = 6 • (a'*b'*c') := calc
    _ = a'^2*(a'+3*b'+3*c') + b'^2*(3*a'+b'+3*c') +
          c'^2*(3*a'+3*b'+c') + 6 • (a'*b'*c') := by ring
    _ = _ := by simp [ha',hb',hc']
  exact congrArg Subtype.val h

theorem degree_one_pair_nested_commute (u a b c d : V) :
    Commute (ι ℝ u) (pair a b * pair c d) :=
  (degree_one_pair_commute u a b).mul_right (degree_one_pair_commute u c d)

theorem angle_pairs_cutoff3 {A : Type*} [Ring A] (a b : A) (hab : Commute a b)
    (ha : a*a=0) (hb : b*b=0) : (a+b)^3 = 0 := by
  have h₁ : a*(a*b)=0 := by rw [←mul_assoc,ha,zero_mul]
  have h₂ : b*(a*b)=0 := by rw [←mul_assoc,←hab.eq,mul_assoc,hb,mul_zero]
  rw [pow_succ',pair_square_expand a b hab ha hb]
  change AddMonoidHom.mulLeft (a+b) (2 • (a*b)) = 0
  rw [map_nsmul]
  change 2 • ((a+b)*(a*b)) = 0
  rw [add_mul,h₁,h₂,add_zero,nsmul_zero]

theorem angle_pairs_cutoff4 {A : Type*} [Ring A] (a b c : A)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (ha : a*a=0) (hb : b*b=0) (hc : c*c=0) : (a+b+c)^4 = 0 := by
  have h₁ : a*(a*b*c)=0 := by rw [←mul_assoc,←mul_assoc,ha,zero_mul,zero_mul]
  have h₂ : b*(a*b*c)=0 := by
    calc
      _ = (a*(b*b))*c := by rw [←mul_assoc,←mul_assoc,←hab.eq,mul_assoc]; noncomm_ring
      _ = 0 := by rw [hb,mul_zero,zero_mul]
  have h₃ : c*(a*b*c)=0 := by
    calc
      _ = (a*b)*(c*c) := by rw [←mul_assoc,←(hac.mul_left hbc).eq,mul_assoc]
      _ = 0 := by rw [hc,mul_zero]
  rw [pow_succ',pair_cube_expand a b c hab hac hbc ha hb hc]
  change AddMonoidHom.mulLeft (a+b+c) (6 • (a*b*c)) = 0
  rw [map_nsmul]
  change 6 • ((a+b+c)*(a*b*c)) = 0
  rw [add_mul,add_mul,h₁,h₂,h₃,add_zero,add_zero,nsmul_zero]

end
end PPT.Four.AngularWedgeCore

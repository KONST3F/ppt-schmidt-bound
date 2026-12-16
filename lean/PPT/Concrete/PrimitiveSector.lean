import PPT.Concrete.Primitives
import PPT.Concrete.SignedGeometry

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section

theorem primitive_diffOn (e : Bool) (k : Nat) :
    DifferentiableOn ℂ (primitive e k) (signHalf e) :=
  fun _ hz => (primitive_deriv e k hz).differentiableAt.differentiableWithinAt

theorem read_normSq (z : ℂ) :
      PPT.Finite.Phase.norm (PPT.Finite.Phase.read complexCoordinates z)=Complex.normSq z := by
  simp only [PPT.Finite.Phase.norm,PPT.Finite.Phase.read,complexCoordinates,Complex.normSq_apply,pow_two]

theorem primitive_segment (w z : ℂ) (hw : ‖w‖=1) (hz : z.re≠0) :
    Segment (Geometry.qnorm (magnitude z.re) (z.im^2)) (Geometry.qreal (magnitude z.re) (z.im^2))
      (fun j => PPT.Finite.Phase.read complexCoordinates (conj w*primitive (positiveSide z.re) (j+1) z)) := by
  let e := positiveSide z.re
  let q := cayley (eps e*z)
  have he : z ∈ signHalf e := by
    change 0<(eps e*z).re
    rw [oriented_magnitude e (z := z) rfl]
    unfold magnitude
    split
    · linarith
    · exact lt_of_le_of_ne (by linarith) hz.symm
  obtain ⟨hn,hr⟩ := signed_cayley_coords z
  change Complex.normSq q = _ at hn
  change q.re = _ at hr
  have hq := signed_cayley_unit e he
  have hg := segmentGap_pos hq
  intro j
  let t : ℝ := if q.re<0 then 1 else 0
  have ht : 0 ≤ t ∧ t≤1 := by unfold t; split <;> norm_num
  have htr : segmentGap q=1+t*q.re := by
    unfold segmentGap t
    split
    · rw [min_eq_right (by linarith),one_mul]
    · rw [min_eq_left (by linarith),zero_mul,add_zero]
  refine ⟨t,ht.1,ht.2,?_⟩
  let F := conj w * primitive e (j+1) z
  have hF : ‖F‖ = 2*‖logRemainder (j+1) q‖ := by
    change ‖conj w*((-2*signK e)*logRemainder (j+1) q)‖=_
    rw [norm_mul,norm_conj,hw,one_mul,norm_mul,norm_mul,norm_neg,show ‖(2:ℂ)‖=2 from by norm_num,
      show ‖(signK e : ℂ)‖=1 from eps_norm e,mul_one]
  have hb := logRemainder_bound (j+1) hq
  have hb' : ‖F‖ ≤ 2*‖q‖^(j+2)/(((j:ℝ)+2)*segmentGap q) := by
    rw [hF]
    have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2)
    change 2*‖logRemainder (j+1) q‖ ≤ 2*(‖q‖^(j+2)/(((j+1+1:Nat):ℝ)*segmentGap q)) at hh
    have hc : ((j+1+1:Nat):ℝ) = (j:ℝ)+2 := by push_cast; ring
    rw [hc,← mul_div_assoc] at hh
    exact hh
  have hh : ‖F‖*(((j:ℝ)+2)*segmentGap q) ≤ 2*‖q‖^(j+2) :=
    (le_div_iff₀ (mul_pos (by positivity) hg)).mp hb'
  have hs := pow_le_pow_left₀ (show 0≤‖F‖*(((j:ℝ)+2)*segmentGap q) by positivity) hh 2
  rw [← hn,← hr,← htr,read_normSq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  change ((j:ℝ)+2)^2*(segmentGap q)^2*‖F‖^2≤4*(‖q‖^2)^(j+2)
  rw [mul_pow,mul_pow,mul_pow] at hs
  rw [← pow_mul] at hs ⊢
  have hm : (j+2)*2=2*(j+2) := Nat.mul_comm _ _
  rw [hm] at hs
  nlinarith only [hs]

end
end PPT.Concrete

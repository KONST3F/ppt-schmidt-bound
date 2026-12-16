
import PPT.Five.SharpBoundary

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators Polynomial
open Complex Metric Set Polynomial
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section
local instance {p : Prop} : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 1500000
variable {n : Nat}

theorem primitive_chord_segment5 (w z : ℂ) (hw : ‖w‖=1) (hz : z.re≠0) :
    PPT.Finite.Five.ChordSegment
      (Geometry.qnorm (magnitude z.re) (z.im^2))
      (primitiveChord5 (Geometry.qreal (magnitude z.re) (z.im^2)))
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
  intro j
  let F := conj w * primitive e (j+1) z
  have hF : ‖F‖ = 2*‖logRemainder (j+1) q‖ := by
    change ‖conj w*((-2*signK e)*logRemainder (j+1) q)‖=_
    rw [norm_mul,norm_conj,hw,one_mul,norm_mul,norm_mul,norm_neg,show ‖(2:ℂ)‖=2 from by norm_num,
      show ‖(signK e : ℂ)‖=1 from eps_norm e,mul_one]
  have hb := logRemainder_sharp5 (j+1) (by omega) hq
  have hK : 0 < (j:ℝ)+2 := by positivity
  have hcast : (((j+1:Nat):ℝ)+1)=(j:ℝ)+2 := by push_cast; ring
  rw [hcast] at hb
  have hc : ‖F‖ ≤ 2*(‖q‖^(j+2)/((j:ℝ)+2)*primitiveChord5 q.re) := by
    rw [hF]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have hp := mul_le_mul_of_nonneg_right hc hK.le
  have he : (2*(‖q‖^(j+2)/((j:ℝ)+2)*primitiveChord5 q.re))*((j:ℝ)+2) =
      2*primitiveChord5 q.re*‖q‖^(j+2) := by field_simp [hK.ne']
  rw [he] at hp
  have HS := pow_le_pow_left₀ (show 0≤‖F‖*((j:ℝ)+2) by positivity) hp 2
  rw [← hn,← hr,read_normSq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  change ((j:ℝ)+2)^2*‖F‖^2 ≤ 4*(primitiveChord5 q.re)^2*(‖q‖^2)^(j+2)
  rw [mul_pow,mul_pow,mul_pow] at HS
  rw [← pow_mul] at HS ⊢
  rw [Nat.mul_comm (j+2) 2] at HS
  nlinarith only [HS]

#print axioms primitive_chord_segment5
end
end PPT.Concrete


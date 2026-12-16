import PPT.Concrete.Gauge
import PPT.Concrete.Probe
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-! Strict positive-definiteness is open among Hermitian matrices. -/

namespace PPT.Concrete

open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {I P : Type} [Fintype I]

def quadRe (A : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

theorem quadRe_smul (A : Matrix I I ℂ) (v : I → ℂ) (t : ℝ) :
    quadRe A (t • v) = t^2 * quadRe A v := by
  unfold quadRe
  change (star ((t : ℂ) • v) ⬝ᵥ (A *ᵥ ((t : ℂ) • v))).re = _
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two]

theorem quadRe_pos {A : Matrix I I ℂ} (h : A.PosDef) {v : I → ℂ} (hv : v ≠ 0) :
    0 < quadRe A v :=
  (Complex.pos_iff.mp (h.dotProduct_mulVec_pos hv)).1

theorem posDef_of_quadRe_pos {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (h : ∀ v : I → ℂ, v ≠ 0 → 0 < quadRe A v) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hA
  intro v hv
  have hh : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
    exact hA.im_star_dotProduct_mulVec_self v
  exact Complex.pos_iff.mpr ⟨h v hv,hh.symm⟩

theorem posDef_open_family [TopologicalSpace P] (A : P → Matrix I I ℂ)
    (hA : Continuous A) (herm : ∀ p, (A p).IsHermitian) (p₀ : P)
    (hp : (A p₀).PosDef) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, (A p).PosDef := by
  let V : Set (I → ℂ) := {v | mass v = 1}
  let N : Set (P × (I → ℂ)) := {q | 0 < quadRe (A q.1) q.2}
  have hc : Continuous (fun q : P × (I → ℂ) => quadRe (A q.1) q.2) := by
    change Continuous (fun q : P × (I → ℂ) =>
      (∑ i, star (q.2 i) * ∑ j, A q.1 i j * q.2 j).re)
    fun_prop
  have hN : IsOpen N := isOpen_lt continuous_const hc
  have hsub : ({p₀} : Set P) ×ˢ V ⊆ N := by
    rintro ⟨p,v⟩ ⟨hp',hv⟩
    have e : p = p₀ := mem_singleton_iff.mp hp'
    subst p
    have hne : v ≠ 0 := by
      intro h
      have hh := mass_eq_zero_iff.mpr h
      rw [show mass v = 1 from hv] at hh
      exact one_ne_zero hh
    exact quadRe_pos hp hne
  obtain ⟨U,W,hU,_,hU₀,hW,hUW⟩ := generalized_tube_lemma isCompact_singleton unitMass_compact hN hsub
  refine ⟨U,hU,hU₀ (mem_singleton _),fun p hp' => posDef_of_quadRe_pos (herm p) ?_⟩
  intro v hv
  have hh := hUW (show (p,normalizeKet v) ∈ U ×ˢ W from ⟨hp',hW (normalizeKet_unit hv)⟩)
  change 0 < quadRe (A p) (normalizeKet v) at hh
  rw [normalizeKet, quadRe_smul] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

end
end PPT.Concrete


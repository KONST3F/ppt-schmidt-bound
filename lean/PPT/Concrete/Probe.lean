import PPT.Concrete.Gauge

/-!
# Compact spectral tests and uniform stability

Normalizing the coefficients together with a proposed eigenvalue makes
the region of possible violations compact. Uniformity then follows from
an ordinary tube lemma, without any spectral-radius continuity theorem.
-/

namespace PPT.Concrete

open Set Metric
open scoped BigOperators
noncomputable section

def badProbe (m : Nat) : Set ((Fin m → ℂ) × ℂ) :=
  {p | mass p.1 + Complex.normSq p.2 = 1 ∧ mass p.1 ≤ Complex.normSq p.2}

theorem badProbe_compact (m : Nat) : IsCompact (badProbe m) := by
  let C : Set (Fin m → ℂ) := {w | ∀ i, w i ∈ Metric.closedBall 0 1}
  let D : Set ℂ := Metric.closedBall 0 1
  have hc : IsCompact C := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hd : IsCompact D := isCompact_closedBall _ _
  have hm : Continuous (fun p : (Fin m → ℂ) × ℂ => mass p.1) :=
    mass_continuous.comp continuous_fst
  have hz : Continuous (fun p : (Fin m → ℂ) × ℂ => Complex.normSq p.2) :=
    Complex.continuous_normSq.comp continuous_snd
  have hclosed : IsClosed (badProbe m) :=
    (isClosed_eq (hm.add hz) continuous_const).inter (isClosed_le hm hz)
  apply (hc.prod hd).of_isClosed_subset hclosed
  rintro ⟨w,z⟩ ⟨h₁,_⟩
  have hw : mass w ≤ 1 :=
    (le_add_of_nonneg_right (Complex.normSq_nonneg z)).trans h₁.le
  have hzz : Complex.normSq z ≤ 1 :=
    (le_add_of_nonneg_left (mass_nonneg w)).trans h₁.le
  have hb (v : ℂ) (h : Complex.normSq v ≤ 1) : v ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq] at h
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)
  exact ⟨fun i => hb _ ((mass_at w i).trans hw), hb z hzz⟩

theorem uniform_nonzero_neighborhood {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    (p₀ : P) {S : Set X} (hS : IsCompact S) (f : P × X → ℂ) (hf : Continuous f)
    (h : ∀ x ∈ S, f (p₀,x) ≠ 0) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, ∀ x ∈ S, f (p,x) ≠ 0 := by
  let N : Set (P × X) := {p | f p ≠ 0}
  have hn : IsOpen N := (isClosed_eq hf continuous_const).isOpen_compl
  have hsub : ({p₀} : Set P) ×ˢ S ⊆ N := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have hp' : p = p₀ := mem_singleton_iff.mp hp
    subst p
    exact h x hx
  obtain ⟨U,V,hU,_,hp,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton hS hn hsub
  exact ⟨U,hU,hp (mem_singleton _),fun p hp x hx => hUV ⟨hp,hV hx⟩⟩

end
end PPT.Concrete


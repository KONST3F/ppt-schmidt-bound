import PPT.Concrete.WitnessFrame
import PPT.Concrete.Eigen

/-! A strictly block-positive witness with negative expectation has a
single negative direction in its square Gram coordinates. -/

namespace PPT.Concrete

open Set Metric Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : Nat}

def twoCoefficients (i j : I) (a b : ℂ) : I → ℂ :=
  Pi.single i a + Pi.single j b

theorem quadRe_two_coefficients (p : I → ℝ) {i j : I} (h : i ≠ j) (a b : ℂ) :
    quadRe (Matrix.diagonal (fun k => (p k : ℂ))) (twoCoefficients i j a b) =
      p i * Complex.normSq a + p j * Complex.normSq b := by
  rw [quadRe_diagonal]
  let F : I → ℝ := fun k => p k * Complex.normSq (twoCoefficients i j a b k)
  change ∑ k, F k = _
  have hs : ∑ k, F k = ∑ k ∈ ({i,j} : Finset I), F k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hi : k ≠ i := fun e => hk (by simp [e])
    have hj : k ≠ j := fun e => hk (by simp [e])
    simp [F, twoCoefficients, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
  rw [hs, Finset.sum_pair h]
  simp [F, twoCoefficients, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm]

theorem mulVec_two_coefficients {J : Type} (X : Matrix J I ℂ)
    (i j : I) (a b : ℂ) :
    X *ᵥ twoCoefficients i j a b =
      a • Matrix.col X i + b • Matrix.col X j := by
  rw [twoCoefficients, Matrix.mulVec_add, Matrix.mulVec_single, Matrix.mulVec_single]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, op_smul_eq_mul, smul_eq_mul]
  ring

theorem only_one_negative
    (W X : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ) (p : PairDim (n+1) → ℝ)
    (hX : Xᴴ * W * X = Matrix.diagonal (fun i => (p i : ℂ)))
    (hpos : ∀ v : PairDim (n+1) → ℂ, v ≠ 0 → (coefficients v).det = 0 →
      0 < tracePair W (ketProjector v))
    {i j : PairDim (n+1)} (hi : p i < 0) (hj : p j < 0) : i = j := by
  by_contra hij
  obtain ⟨a,b,hn,hs⟩ :=
    singular_combination (coefficients (X.col i)) (coefficients (X.col j))
  let v := twoCoefficients i j a b
  let y := X *ᵥ v
  have hd : (coefficients y).det = 0 := by
    unfold y v
    rw [mulVec_two_coefficients]
    exact hs
  have hnon : 0 ≤ quadRe W y := by
    by_cases h : y = 0
    · simp [h, quadRe]
    · rw [← tracePair_ket]
      exact (hpos y h hd).le
  have hneg : quadRe W y < 0 := by
    rw [show y = X *ᵥ v from rfl, ← quadRe_congruence, hX, show v = twoCoefficients i j a b from rfl,
      quadRe_two_coefficients p hij]
    rcases hn with ha | hb
    · have h₁ := mul_neg_of_neg_of_pos hi (Complex.normSq_pos.mpr ha)
      have h₂ := mul_nonpos_of_nonpos_of_nonneg hj.le (Complex.normSq_nonneg b)
      linarith
    · have h₁ := mul_nonpos_of_nonpos_of_nonneg hi.le (Complex.normSq_nonneg a)
      have h₂ := mul_neg_of_neg_of_pos hj (Complex.normSq_pos.mpr hb)
      linarith
  exact hneg.not_ge hnon

theorem add_small_positive_weights {p : I → ℝ}
    (h₀ : ∑ i,p i < 0) (huniq : ∀ i j, p i < 0 → p j < 0 → i = j) :
    ∃ (i : I) (t : ℝ), 0 < t ∧ p i + t < 0 ∧
      (∀ j, j ≠ i → 0 < p j + t) ∧ ∑ j,(p j + t) < 0 := by
  classical
  have hi : ∃ i, p i < 0 := by
    by_contra! h
    exact h₀.not_ge (Finset.sum_nonneg fun i _ => h i)
  obtain ⟨i,hi⟩ := hi
  have _ : Nonempty I := ⟨i⟩
  let N := (Fintype.card I : ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  let s := ∑ i,p i
  have hs : s < 0 := h₀
  let t := -s / (2*N)
  have ht : 0 < t := div_pos (neg_pos.mpr hs) (mul_pos (by positivity) hN)
  have hother (j : I) (hj : j ≠ i) : 0 < p j+t := by
    have hn : 0 ≤ p j := le_of_not_gt fun h => hj (huniq j i h hi)
    exact add_pos_of_nonneg_of_pos hn ht
  have hsum : ∑ j,(p j+t) < 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change s + N*t < 0
    have he : N*t = -s/2 := by
      unfold t
      field_simp
    rw [he]
    linarith
  refine ⟨i,t,ht,?_,hother,hsum⟩
  by_contra! hn
  exact hsum.not_ge (Finset.sum_nonneg fun j _ => if h : j=i then h ▸ hn else (hother j h).le)

/-- The adjusted witness is a scalar quadratic form. Its positive shift
is the squared norm in the exact Gram coordinates. No additional
spectral theorem or positivity axiom is invoked. -/
theorem signed_ensemble {ρ W : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ}
    (hρ : ρ.PosDef) (hW : W.IsHermitian) (hneg : tracePair W ρ < 0)
    (hs : ∀ v : PairDim (n+1) → ℂ, v ≠ 0 → (coefficients v).det = 0 →
      0 < tracePair W (ketProjector v)) :
    ∃ (X : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ) (p : PairDim (n+1) → ℝ)
      (j₀ : PairDim (n+1)) (q : (PairDim (n+1) → ℂ) → ℝ),
      IsUnit X.det ∧ X * Xᴴ = ρ ∧ p j₀ < 0 ∧ (∀ j, j ≠ j₀ → 0 < p j) ∧
      (∑ j,p j) < 0 ∧
      (∀ v, v ≠ 0 → (coefficients v).det = 0 → 0 < q v) ∧
      ∀ z, q (X *ᵥ z) = ∑ j, p j * Complex.normSq (z j) := by
  classical
  obtain ⟨X,p,hX,hgram,hdiag,ht⟩ := witness_ensemble hρ hW
  have hsum : ∑ j,p j < 0 := ht ▸ hneg
  have hu (i j : PairDim (n+1)) (hi : p i < 0) (hj : p j < 0) : i = j :=
    only_one_negative W X p hdiag hs hi hj
  obtain ⟨i,t,htp,hi,hrest,htsum⟩ := add_small_positive_weights hsum hu
  let q : (PairDim (n+1) → ℂ) → ℝ := fun v => quadRe W v + t * mass (X⁻¹ *ᵥ v)
  refine ⟨X,fun j => p j+t,i,q,hX,hgram,hi,hrest,htsum,?_ ,?_⟩
  · intro v hn hd
    unfold q
    apply add_pos_of_pos_of_nonneg
    · rw [← tracePair_ket]
      exact hs _ hn hd
    · exact mul_nonneg htp.le (mass_nonneg _)
  · intro z
    unfold q
    rw [← quadRe_congruence, hdiag, quadRe_diagonal, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul X hX, Matrix.one_mulVec, mass, Finset.mul_sum]
    simp_rw [add_mul]
    exact Finset.sum_add_distrib.symm

end
end PPT.Concrete


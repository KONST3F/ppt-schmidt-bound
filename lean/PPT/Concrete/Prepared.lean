import PPT.Concrete.Columns
import PPT.Concrete.WitnessSigns

/-! Strictly PPT normalized physical matrices before the final
simple-spectrum perturbation of the leading letter. -/

namespace PPT.Concrete
open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker
noncomputable section

structure PreparedPencil (d : Nat) where
  m : Nat
  a : Fin (m+1) → ℂ
  Y : Fin (m+1) → Matrix (Fin d) (Fin d) ℂ
  pos : (assembledDensity a Y).PosDef
  posPT : (partialTranspose (assembledDensity a Y)).PosDef
  maxWeight : ∀ i, Complex.normSq (a i) ≤ Complex.normSq (a 0)
  weight_one : ∑ i, Complex.normSq (a i) = 1
  cut : ∀ u ∈ badProbe (m+1), (combined Y u.1 - u.2 • 1).det ≠ 0

theorem prepare_pencil {n : Nat} (hd : 1 ≤ n)
    {ρ W : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ}
    (hρ : ρ.PosDef) (hΓ : (partialTranspose ρ).PosDef) (hW : W.IsHermitian) (hneg : tracePair W ρ < 0)
    (hs : ∀ v : PairDim (n+1) → ℂ, v ≠ 0 → (coefficients v).det = 0 →
      0 < tracePair W (ketProjector v)) :
    Nonempty (PreparedPencil (n+1)) := by
  classical
  have _ : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨X,p,j₀,q,_,hGram,hp₀,hpp,hsum,hqs,hq⟩ := signed_ensemble hρ hW hneg hs
  obtain ⟨m,e,he0,hem⟩ := finite_head_index p j₀
  let A₀ := pickedColumn X (e none)
  let A (i : Fin (m+1)) := pickedColumn X (e (some i))
  have hpos (i : Fin (m+1)) : 0 < p (e (some i)) := by
    apply hpp
    rw [← he0]
    exact fun h => Option.some_ne_none i (e.injective h)
  let B : ℝ := ∑ i : Fin (m+1), p (e (some i))
  have hB : 0 < B := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hB₀ : p (e none) + B < 0 := by
    have hh := Equiv.sum_comp e p
    rw [← hh, Fintype.sum_option] at hsum
    exact hsum
  have h₀ : p (e none) < 0 := by rwa [he0]
  have hq0 : q 0 = 0 := by simpa using hq 0
  have hA₀ : IsUnit A₀.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    let x := X.col (e none)
    have hcase : q x = p (e none) := by
      change q (X.col (e none)) = p (e none)
      rw [← Matrix.mulVec_single_one X (e none), hq]
      simp [Pi.single_apply, apply_ite, Finset.sum_ite_eq']
    have hne : x ≠ 0 := by
      intro hx
      rw [hx,hq0] at hcase
      exact h₀.ne hcase.symm
    exact h₀.not_ge ((hcase ▸ hqs x hne hz).le)
  let C := A₀⁻¹
  have hC : IsUnit C.det := A₀.isUnit_nonsing_inv_det hA₀
  let a : Fin (m+1) → ℂ := fun i => (Real.sqrt (p (e (some i))/B) : ℂ)
  have ha (i : Fin (m+1)) : Complex.normSq (a i) = p (e (some i))/B := by
    change Complex.normSq (Real.sqrt (p (e (some i))/B) : ℂ) = _
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (div_nonneg (hpos i).le hB.le)]
  have han (i : Fin (m+1)) : a i ≠ 0 := Complex.normSq_pos.mp (ha i ▸ div_pos (hpos i) hB)
  let Y : Fin (m+1) → Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i => (a i)⁻¹ • (C * A i)
  have hY (i : Fin (m+1)) : C * A i = a i • Y i := by
    change C * A i = a i • ((a i)⁻¹ • (C * A i))
    rw [smul_smul, mul_inv_cancel₀ (han i), one_smul]
  have hAC : A₀ * C = 1 := Matrix.mul_nonsing_inv A₀ hA₀
  have hCA : C * A₀ = 1 := Matrix.nonsing_inv_mul A₀ hA₀
  have hphys : assembledDensity a Y = leftFilter C ρ := by
    rw [← hGram]
    exact assembledDensity_filter C X e a Y hCA hY
  have hP : (assembledDensity a Y).PosDef := by
    rw [hphys]
    exact leftFilter_posDef hC hρ
  have hPT : (partialTranspose (assembledDensity a Y)).PosDef := by
    rw [hphys, leftFilter_gamma]
    have hC' : IsUnit (C.map star).det := by
      change IsUnit ((starRingEnd ℂ).mapMatrix C).det
      rw [← RingHom.map_det]
      exact hC.map (starRingEnd ℂ)
    exact leftFilter_posDef hC' hΓ
  have hmax (i : Fin (m+1)) : Complex.normSq (a i) ≤ Complex.normSq (a 0) := by
    rw [ha,ha]
    exact div_le_div_of_nonneg_right (hem i) hB.le
  have ha₁ : ∑ i, Complex.normSq (a i) = 1 := by
    simp_rw [ha, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hB.ne'
  refine ⟨{ m:=m, a:=a, Y:=Y, pos:=hP, posPT:=hPT, maxWeight:=hmax, weight_one:=ha₁, cut:=?_ }⟩
  rintro ⟨w,z⟩ ⟨hwz,hw⟩ hbad
  let u : Option (Fin (m+1)) → ℂ := fun i => i.elim (-z) (fun i => w i * (a i)⁻¹)
  let v := X *ᵥ (u ∘ e.symm)
  have hA₀Y (i : Fin (m+1)) : A₀ * Y i = (a i)⁻¹ • A i := by
    unfold Y
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  have hRe : coefficients v = A₀ * (combined Y w - z • 1) := by
    unfold v
    rw [coefficients_combination, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_add_neg, ← neg_smul]
    have he : A₀ * combined Y w = ∑ i, (w i * (a i)⁻¹) • A i := by
      unfold combined
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_smul, hA₀Y, smul_smul]
    rw [he]
    change -z • A₀ + ∑ i, (w i * (a i)⁻¹) • A i = _
    exact add_comm _ _
  have hvSing : (coefficients v).det = 0 := by rw [hRe, Matrix.det_mul, hbad, mul_zero]
  have hqn : 0 ≤ q v := by
    by_cases h : v=0
    · rw [h,hq0]
    · exact (hqs _ h hvSing).le
  have hqt (i : Fin (m+1)) : p (e (some i)) * Complex.normSq (u (some i)) =
      B * Complex.normSq (w i) := by
    change p (e (some i)) * Complex.normSq (w i * (a i)⁻¹) = _
    rw [Complex.normSq_mul, Complex.normSq_inv, ha]
    field_simp [hB.ne', (hpos i).ne']
  have hv : q v = p (e none)*Complex.normSq z + B * mass w := by
    unfold v
    rw [hq]
    simp only [Function.comp_apply]
    rw [reindexed_diagonal e u]
    change p (e none) * Complex.normSq (-z) + _ = _
    rw [Complex.normSq_neg]
    simp_rw [hqt, mass, Finset.mul_sum]
  have hzw : 0 < Complex.normSq z := by
    change mass w + Complex.normSq z = 1 at hwz
    change mass w ≤ Complex.normSq z at hw
    linarith
  have hp := mul_neg_of_neg_of_pos hB₀ hzw
  have hm := mul_le_mul_of_nonneg_left (show mass w ≤ Complex.normSq z from hw) hB.le
  rw [hv] at hqn
  nlinarith only [hp,hm,hqn]

end
end PPT.Concrete


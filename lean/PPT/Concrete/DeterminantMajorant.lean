import PPT.Concrete.SignedBoundary
import Mathlib.Analysis.MeanInequalities

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators Polynomial
open Complex Polynomial
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section

variable {n m : Nat}

theorem det_shift_of_char (M : CMat n) (z : Fin n → ℂ)
    (hχ : M.charpoly = ∏ j, (X-C (z j))) (a : ℂ) :
    (a • (1:CMat n)+M).det = ∏ j, (a+z j) := by
  have he := congrArg (Polynomial.eval (-a)) hχ
  rw [Matrix.eval_charpoly,scalar_matrix,neg_smul,← neg_add',
    Matrix.det_neg,Polynomial.eval_prod] at he
  simp only [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X] at he
  simp_rw [show ∀ j : Fin n, -a-z j = -(a+z j) by intro j; ring] at he
  rw [Finset.prod_neg,Finset.card_univ] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

theorem det_affine_of_char (M : CMat n) (z : Fin n → ℂ)
    (hχ : M.charpoly = ∏ j, (X-C (z j))) (a b : ℂ) :
    (a • (1:CMat n)+b • M).det = ∏ j, (a+b*z j) := by
  by_cases hb : b=0
  · simp [hb,Finset.prod_const]
  · have hb' : b*(a/b)=a := by field_simp
    have hh : a • (1:CMat n)+b • M = b • ((a/b) • (1:CMat n)+M) := by
      rw [smul_add,smul_smul,hb']
    have hpow : b ^ Fintype.card (Fin n) = ∏ i : Fin n,b := by simp
    rw [hh,Matrix.det_smul,det_shift_of_char M z hχ (a/b),hpow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [_root_.mul_add,hb']

theorem plain_amgm (hn : 0<n) (x : Fin n → ℝ) (hx : ∀ i, 0≤x i) :
    (∏ i, x i) ≤ ((∑ i, x i)/(n:ℝ))^n := by
  have hh : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1:ℝ)) x
    (fun _ _=>zero_le_one) (by simpa using hh) (fun i _=>hx i)
  simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => hx i)) _) h n
  rw [← Real.rpow_natCast,← Real.rpow_mul (Finset.prod_nonneg (fun i _=>hx i)),
    inv_mul_cancel₀ hh.ne',Real.rpow_one] at hp
  exact hp

def concreteComb (Y : Fin m → CMat n) (w : Fin m → ℂ) : CMat n :=
  PPT.Singular.combination (List.finRange m) Y w

def determinant_budget (Y : Fin m → CMat n) (a : ℂ) (w : Fin m → ℂ) : ℝ :=
  Complex.normSq a + (∑ i, Complex.normSq (w i)) +
    2/(n:ℝ)*(conj a*Matrix.trace (concreteComb Y w)).re

theorem determinant_majorant (Y : Fin m → CMat n) (hdisk : DiskTest Y)
    (a : ℂ) (w : Fin m → ℂ) (hn : 0<n) :
    0 ≤ determinant_budget Y a w ∧
    ‖(a • (1:CMat n)+(concreteComb Y w)).det‖^2 ≤
      (determinant_budget Y a w)^n := by
  let M := concreteComb Y w
  let z := spectralLabels M
  have hz (i : Fin n) : Complex.normSq (z i) ≤ ∑ j, Complex.normSq (w j) := by
    have hh := (cone_complex_iff _).1 (hdisk w (z i) (spectralLabels_eigen M i))
    have ht := hh.2
    rw [Complex.sub_re,square_complex,Complex.ofReal_re] at ht
    unfold PPT.Inertia.normSq at ht
    rw [total_fin_C,re_fin_sum] at ht
    simp only [square_complex,Complex.ofReal_re] at ht
    linarith
  have ht : M.trace=∑ i,z i := by
    rw [Matrix.trace_eq_sum_roots_charpoly,spectralLabels_roots M]
    rfl
  have htrace : (∑ i, (conj a*z i).re)=(conj a*M.trace).re := by
    rw [ht,Finset.mul_sum,re_fin_sum]
  have hs : (∑ i, Complex.normSq (a+z i)) ≤ (n:ℝ) * determinant_budget Y a w := by
    calc
      _ ≤ ∑ i, (Complex.normSq a + (∑ j, Complex.normSq (w j)) + 2*(conj a*z i).re) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.normSq_add]
        have he : (a*conj (z i)).re=(conj a*z i).re := by
          simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
          ring
        rw [he]
        linarith [hz i]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
          ← Finset.mul_sum,htrace]
        unfold determinant_budget
        change _ = (n:ℝ)*(Complex.normSq a+(∑ i,Complex.normSq (w i))+2/(n:ℝ)*(conj a*M.trace).re)
        field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hav : (∑ i, Complex.normSq (a+z i))/(n:ℝ) ≤ determinant_budget Y a w :=
    (div_le_iff₀ hnR).mpr (by rw [mul_comm]; exact hs)
  have hnn : 0≤(∑ i, Complex.normSq (a+z i))/(n:ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _=>Complex.normSq_nonneg _) hnR.le
  refine ⟨hnn.trans hav,?_⟩
  have hχ : M.charpoly=∏ j,(X-C (z j)) := (Classical.choose_spec (labelled_charpoly M)).2.1
  change ‖(a • (1:CMat n)+M).det‖^2 ≤ _
  rw [← Complex.normSq_eq_norm_sq,← one_smul ℂ M,det_affine_of_char M z hχ,
    map_prod]
  simp only [one_mul]
  exact (plain_amgm hn (fun i=>Complex.normSq (a+z i)) (fun _=>Complex.normSq_nonneg _)).trans
    (pow_le_pow_left₀ hnn hav _)

end
end PPT.Concrete

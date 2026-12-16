import PPT.Low.QubitCholesky
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Coercivity of the determinant-normalized local filtering objective. -/
namespace PPT.Low
open Matrix
open scoped BigOperators Kronecker ComplexConjugate

noncomputable section

abbrev QubitPair := Bool × Bool
abbrev PairMat := Matrix QubitPair QubitPair ℂ

def QuadraticNonneg (A : PairMat) : Prop := ∀ x : QubitPair → ℂ,
  (∑ i, ∑ j, star (x i)*A i j*x j).re ≥ 0

def score (ρ : PairMat) (q : FilterParam × FilterParam) : ℝ :=
  (Matrix.trace (ρ*(paramMatrix q.1 ⊗ₖ paramMatrix q.2))).re

theorem param_continuous_entry (i j : Bool) :
    Continuous (fun p : FilterParam => paramMatrix p i j) := by
  have hn : Continuous (fun p : FilterParam => offdiag p) :=
    by
      simp only [offdiag, Complex.mk_eq_add_mul_I]
      have a : Continuous (fun p : FilterParam => (p 2 : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_apply 2)
      have b : Continuous (fun p : FilterParam => (p 3 : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_apply 3)
      exact a.add (b.mul continuous_const)
  cases i <;> cases j
  · change Continuous (fun p : FilterParam => (p 0 : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_apply 0)
  · exact hn
  · exact Complex.continuous_conj.comp hn
  · change Continuous (fun p : FilterParam => (p 1 : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_apply 1)

theorem score_continuous (ρ : PairMat) : Continuous (score ρ) := by
  unfold score
  apply Complex.continuous_re.comp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply continuous_finsetSum _ (fun i _ => ?_)
  apply continuous_finsetSum _ (fun j _ => ?_)
  exact continuous_const.mul (((param_continuous_entry j.1 i.1).comp continuous_fst).mul
    ((param_continuous_entry j.2 i.2).comp continuous_snd))

theorem trace_param (p : FilterParam) : Matrix.trace (paramMatrix p) = (filterTrace p : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, filterTrace, Complex.ofReal_add]
  change (p 1 : ℂ)+(p 0 : ℂ)=(p 0 : ℂ)+(p 1 : ℂ)
  exact add_comm _ _

theorem trace_congruence_nonneg (ρ : PairMat) (hρ : QuadraticNonneg ρ) (K : PairMat) :
    0 ≤ (Matrix.trace (K*ρ*Kᴴ)).re := by
  have E (i : QubitPair) : (K*ρ*Kᴴ) i i = ∑ j, ∑ k, K i k*ρ k j*star (K i j) := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  simp only [Matrix.trace,Matrix.diag_apply,E,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have t := hρ (fun j => star (K i j))
  simp only [star_star] at t
  rw [Finset.sum_comm] at t
  exact t

theorem filter_score (ρ : PairMat) (q : FilterParam × FilterParam) (h₁ : detOne q.1)
    (h₂ : detOne q.2) :
    score ρ q = (Matrix.trace ((triangular q.1 ⊗ₖ triangular q.2)*ρ*
      (triangular q.1 ⊗ₖ triangular q.2)ᴴ)).re := by
  unfold score
  rw [← triangular_gram h₁, ← triangular_gram h₂, Matrix.mul_kronecker_mul,
      ← Matrix.conjTranspose_kronecker, Matrix.trace_mul_cycle', Matrix.mul_assoc]

theorem score_lower (ρ : PairMat) (hρ : QuadraticNonneg ρ) (ε : ℝ)
    (q : FilterParam × FilterParam) (h₁ : detOne q.1) (h₂ : detOne q.2) :
    ε*filterTrace q.1*filterTrace q.2 ≤ score (ρ+ (ε : ℂ) • (1 : PairMat)) q := by
  have hp : 0 ≤ score ρ q := by
    rw [filter_score ρ q h₁ h₂]
    exact trace_congruence_nonneg ρ hρ _
  unfold score at *
  rw [add_mul,smul_mul_assoc,one_mul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_kronecker,
      trace_param,trace_param]
  change _ ≤ (Matrix.trace (ρ * (paramMatrix q.1 ⊗ₖ paramMatrix q.2)) +
    (ε : ℂ)*((filterTrace q.1 : ℂ)*(filterTrace q.2 : ℂ))).re
  rw [Complex.add_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith

theorem pos_shift_filter_minimum (ρ : PairMat) (hρ : QuadraticNonneg ρ) (ε : ℝ) (hε : 0<ε) :
    let A := ρ + (ε : ℂ) • (1 : PairMat)
    ∃ p : FilterParam × FilterParam, detOne p.1 ∧ detOne p.2 ∧
      ∀ q : FilterParam × FilterParam, detOne q.1 → detOne q.2 → score A p ≤ score A q :=
  det_one_filter_minimizer _ (score_continuous _) ε hε (score_lower ρ hρ ε)

end
end PPT.Low

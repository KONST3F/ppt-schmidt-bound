import PPT.Four.ExteriorGrading
import Mathlib.Tactic.Abel

namespace PPT.Four.ExteriorGrading
open PPT.Four.SmoothExterior PPT.Four.PhaseConnection PPT.Four.ExteriorFTC
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ}
local notation "Eₙ" => (Fin (n+1) → ℝ)
local notation "Lₙ" => (Module.Dual ℝ Eₙ)
local notation "Aₙ" => (Form Eₙ Lₙ)

theorem AtGrade.sub {p : Eₙ} {K : Submodule ℝ Lₙ} {k : ℕ} {a b : Aₙ}
    (ha : AtGrade p K k a) (hb : AtGrade p K k b) : AtGrade p K k (a-b) := by
  unfold AtGrade at *
  rw [map_sub]
  exact Submodule.sub_mem _ ha hb

theorem AtGrade.sum {p : Eₙ} {K : Submodule ℝ Lₙ} {k : ℕ}
    {I : Type*} (s : Finset I) (a : I→Aₙ) (h : ∀ i∈s, AtGrade p K k (a i)) :
    AtGrade p K k (∑ i∈s, a i) := by
  unfold AtGrade at *
  rw [map_sum]
  exact Submodule.sum_mem _ h

theorem AtGrade.ofScalar (p : Eₙ) (K : Submodule ℝ Lₙ) (f : Smooth Eₙ) :
    AtGrade p K 0 (Fsc f) := by
  rw [AtGrade,eval_Fsc,Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (wedgeSpan_one K)

theorem AtGrade.D_Fsc {p : Eₙ} {K : Submodule ℝ Lₙ} {f : Smooth Eₙ} (hf : de p f∈K) :
    AtGrade p K 1 (D (Fsc f)) := by
  rw [AtGrade,eval_D_Fsc]
  exact wedgeSpan_ι hf

theorem AtGrade.oneForm {p : Eₙ} {K : Submodule ℝ Lₙ} {l : Lₙ} (hl : l∈K) :
    AtGrade p K 1 (SmoothExterior.oneForm Eₙ Lₙ l) := by
  rw [AtGrade,SmoothExterior.oneForm,evalAt_ofWedge]
  exact wedgeSpan_ι hl

theorem AtGrade.scalar_mul {p : Eₙ} {K : Submodule ℝ Lₙ} {k : ℕ}
    (f : Smooth Eₙ) {ω : Aₙ} (h : AtGrade p K k ω) : AtGrade p K k (Fsc f * ω) := by
  have hh := AtGrade.mul (AtGrade.ofScalar p K f) h
  rwa [Nat.zero_add] at hh

theorem AtGrade.phaseCorrection
    {p : Eₙ} {K : Submodule ℝ Lₙ} {u v c b : Smooth Eₙ} {ω : Aₙ}
    (hu : de p u∈K) (hv : de p v∈K) (hω : AtGrade p K 1 ω) :
    AtGrade p K 1 (PhaseConnection.phaseCorrection u v c b ω) :=
  AtGrade.sub (AtGrade.scalar_mul c (AtGrade.sub (AtGrade.scalar_mul u (AtGrade.D_Fsc hv))
      (AtGrade.scalar_mul v (AtGrade.D_Fsc hu)))) (AtGrade.scalar_mul b hω)

theorem AtGrade.D_phaseCorrection {p : Eₙ} {K : Submodule ℝ Lₙ}
    {u v c b : Smooth Eₙ} {ω : Aₙ}
    (hu : de p u∈K) (hv : de p v∈K) (hc : de p c∈K) (hb : de p b∈K)
    (hω : AtGrade p K 1 ω) (hDω : AtGrade p K 2 (D ω)) :
    AtGrade p K 2 (D (PhaseConnection.phaseCorrection u v c b ω)) := by
  simp only [PhaseConnection.phaseCorrection,map_sub,D_mul_Fsc,D_D,mul_zero,add_zero]
  have hu₁ := AtGrade.D_Fsc (p := p) (K := K) (f := u) hu
  have hv₁ := AtGrade.D_Fsc (p := p) (K := K) (f := v) hv
  have hc₁ := AtGrade.D_Fsc (p := p) (K := K) (f := c) hc
  have hb₁ := AtGrade.D_Fsc (p := p) (K := K) (f := b) hb
  exact AtGrade.sub (AtGrade.add (AtGrade.mul hc₁ (AtGrade.sub (AtGrade.scalar_mul u hv₁)
    (AtGrade.scalar_mul v hu₁))) (AtGrade.scalar_mul c (AtGrade.sub (AtGrade.mul hu₁ hv₁)
      (AtGrade.mul hv₁ hu₁)))) (AtGrade.add (AtGrade.mul hb₁ hω) (AtGrade.scalar_mul b hDω))

theorem even_closed_D_of_odd (ω : Aₙ) (hω : twist Eₙ Lₙ ω = -ω) :
    IsEvenClosed (D ω) := by
  refine ⟨?_,D_D ω⟩
  change twist Eₙ Lₙ (extD Eₙ Lₙ axis coord ω) = _
  rw [twist_extD,hω,map_neg (extD Eₙ Lₙ axis coord)]
  exact @neg_neg Aₙ inferInstance _

theorem twist_D_Fsc (f : Smooth Eₙ) : twist Eₙ Lₙ (D (Fsc f)) = -D (Fsc f) := by
  exact congrArg Neg.neg (congrArg (D (n:=n)) (twist_ofScalar Eₙ Lₙ f)) ▸
    twist_extD Eₙ Lₙ axis coord (Fsc f)

theorem twist_phaseCorrection (u v c b : Smooth Eₙ) (ω : Aₙ) (hω : twist Eₙ Lₙ ω = -ω) :
    twist Eₙ Lₙ (PhaseConnection.phaseCorrection u v c b ω) =
      -PhaseConnection.phaseCorrection u v c b ω := by
  have hs (f : Smooth Eₙ) : twist Eₙ Lₙ (Fsc f) = Fsc f := twist_ofScalar Eₙ Lₙ f
  have nR (x y : Aₙ) : x*(-y) = -(x*y) := map_neg (LinearMap.mulLeft ℝ x) y
  have nSub (x y : Aₙ) : -x - -y = -(x-y) := by abel
  simp only [PhaseConnection.phaseCorrection,map_sub,map_mul,hs,twist_D_Fsc,hω,nR,nSub]

end
end PPT.Four.ExteriorGrading


import PPT.Four.Angles
import PPT.Four.Horizontal
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases

namespace PPT.Four.AngularForms
open scoped BigOperators ComplexConjugate
open PPT.Four.Angles

abbrev Factor (n : Nat) := (Fin n → ℝ) × (Fin (n+1) → ℝ)
abbrev P := Factor 3 × Factor 3 × Factor 2

def projectL : P →ₗ[ℝ] Factor 3 := LinearMap.fst _ _ _
def projectM : P →ₗ[ℝ] Factor 3 := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
def projectR : P →ₗ[ℝ] Factor 2 := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

def phaseEval {n : Nat} (j : Fin (n+1)) : Factor n →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp (LinearMap.snd _ _ _)

noncomputable def thetaFactor {n : Nat} (p : Factor n) : Factor n →ₗ[ℝ] ℝ :=
  ∑ j : Fin (n+1), (amp p.1 j)^2 • phaseEval j

@[simp] theorem thetaFactor_apply {n : Nat} (p v : Factor n) :
    thetaFactor p v = ∑ j, (amp p.1 j)^2 * v.2 j := by
  simp [thetaFactor,phaseEval,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem thetaFactor_unit_phase {n : Nat} (p : Factor n) :
    thetaFactor p (0,1) = 1 := by rw [thetaFactor_apply]; simpa only [Pi.one_apply,mul_one] using amp_sq_sum p.1

theorem thetaFactor_zero_phase {n : Nat} (p : Factor n) :
    thetaFactor p (0,0) = 0 := by simp

noncomputable def theta (p : P) (i : Fin 3) : P →ₗ[ℝ] ℝ :=
  if i = 0 then (thetaFactor p.1).comp projectL
  else if i = 1 then (thetaFactor p.2.1).comp projectM
  else (thetaFactor p.2.2).comp projectR

def vertical (i : Fin 3) : P :=
  ( (0,if i=0 then 1 else 0),
    (0,if i=1 then 1 else 0),
    (0,if i=2 then 1 else 0) )

theorem theta_vertical (p : P) (i j : Fin 3) :
    theta p i (vertical j) = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [theta,vertical,projectL,projectM,projectR,amp_sq_sum]

theorem vertical_independent (p : P) : LinearIndependent ℝ vertical :=
  PPT.Four.Horizontal.independent_of_vertical_duals vertical (theta p) (theta_vertical p)

theorem params_finrank : Module.finrank ℝ P = 19 := by
  dsimp [P,Factor]
  simp [Module.finrank_prod,Fintype.card_fin]

end PPT.Four.AngularForms

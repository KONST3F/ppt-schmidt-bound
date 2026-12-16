import PPT.Four.AngularDeterminant
import PPT.Four.AngularWedgeCore
import Mathlib.Tactic.FinCases

/-! The exact shape of the contact form and curvature on each polar factor. -/
namespace PPT.Four.AngularWedgeFactor

open PPT.Four.Angles PPT.Four.AngularCoordinates PPT.Four.AngularJacobian
open PPT.Four.AngularDeterminant PPT.Four.AngularWedgeCore
open ExteriorAlgebra
open scoped BigOperators
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def weightDerivative {n : Nat} (t : Fin n → ℝ) (j : Fin (n+1)) :
    Module.Dual ℝ (Factor n) :=
  (fderiv ℝ (fun x => (amp x j)^2) t).toLinearMap.comp (LinearMap.fst _ _ _)

def radiusDerivative {n : Nat} (t : Fin n → ℝ) (j : Fin (n+1)) :
    Module.Dual ℝ (Factor n) :=
  (derivative t j.val).toLinearMap.comp (LinearMap.fst _ _ _)

@[simp] theorem radiusDerivative_zero {n : Nat} (t : Fin n → ℝ) :
    radiusDerivative t 0 = 0 := by
  refine LinearMap.ext (fun v => ?_)
  change derivative t 0 v.1 = 0
  rw [derivative_zero]; rfl

@[simp] theorem radiusDerivative_succ {n : Nat} (t : Fin n → ℝ) (i : Fin n) :
    radiusDerivative t i.succ = radialRow t i := rfl

@[simp] theorem weightDerivative_last {n : Nat} (t : Fin n → ℝ) :
    weightDerivative t (Fin.last n) = radiusDerivative t (Fin.last n) := by
  unfold weightDerivative radiusDerivative
  rw [derivative_amp_square_last]
  rfl

theorem weightDerivative_castSucc {n : Nat} (t : Fin n → ℝ) (i : Fin n) :
    weightDerivative t i.castSucc = radiusDerivative t i.castSucc-radiusDerivative t i.succ := by
  unfold weightDerivative
  rw [derivative_amp_square_castSucc]
  rfl

def thetaLocal {n : Nat} (p : Factor n) : Module.Dual ℝ (Factor n) :=
  ∑ j : Fin (n+1), (amp p.1 j)^2 • evalPhase j

theorem thetaLocal_eq {n : Nat} (p : Factor n) :
    thetaLocal p = evalPhase 0 +
      ∑ i : Fin n, radiusMass p.1 (i.val+1) • phaseRow i.succ := by
  refine LinearMap.ext (fun v => ?_)
  simp only [thetaLocal,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
     LinearMap.sub_apply,evalPhase_apply,phaseRow_succ,smul_eq_mul]
  exact mass_rewrite p.1 v.2

def thetaLift {n : Nat} (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] V) (p : Factor n) : X V :=
  ι ℝ (L (thetaLocal p))

def curvatureLift {n : Nat} (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] V) (t : Fin n → ℝ) : X V :=
  ∑ j : Fin (n+1), pair (L (weightDerivative t j)) (L (evalPhase j))

def anglePair {n : Nat} (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] V)
    (t : Fin n → ℝ) (i : Fin n) : X V :=
  pair (L (radialRow t i)) (L (phaseRow i.succ))

theorem thetaLift_eq {n : Nat} (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] V) (p : Factor n) :
    thetaLift L p = ι ℝ (L (evalPhase 0)) +
      ∑ i : Fin n, radiusMass p.1 (i.val+1) • ι ℝ (L (phaseRow i.succ)) := by
  simp [thetaLift,thetaLocal_eq]

private theorem telescoping_products {A : Type*} [Ring A] {n : Nat}
    (a b : Fin (n+1) → A) (ha : a 0=0) :
    (∑ i : Fin n, (a i.castSucc - a i.succ) * b i.castSucc) +
      a (Fin.last n) * b (Fin.last n) =
    ∑ i : Fin n, a i.succ * (b i.succ-b i.castSucc) := by
  have h : (∑ i : Fin n, a i.castSucc * b i.castSucc) + a (Fin.last n) * b (Fin.last n) =
      ∑ i : Fin n, a i.succ * b i.succ := by
    calc
      _ = ∑ i : Fin (n+1), a i * b i := (Fin.sum_univ_castSucc _).symm
      _ = _ := by rw [Fin.sum_univ_succ,ha,zero_mul,zero_add]
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← h]
  abel

theorem curvatureLift_eq {n : Nat} (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] V) (t : Fin n → ℝ) :
    curvatureLift L t = ∑ i, anglePair L t i := by
  unfold curvatureLift
  rw [Fin.sum_univ_castSucc]
  simp only [anglePair, pair, phaseRow_succ, weightDerivative_castSucc,
    weightDerivative_last, map_sub, ←radiusDerivative_succ]
  refine telescoping_products (fun j => ι ℝ (L (radiusDerivative t j)))
    (fun j => ι ℝ (L (evalPhase j))) ?_
  simp

/-- Two complex radial coordinates produce a cubic-zero curvature on a factor. -/
theorem curvature_pow_three (L : Module.Dual ℝ (Factor 2) →ₗ[ℝ] V) (t : Fin 2 → ℝ) :
    curvatureLift L t ^ 3 = 0 := by
  rw [curvatureLift_eq,Fin.sum_univ_two]
  exact angle_pairs_cutoff3 _ _ (pair_commute _ _ _ _) (pair_nil _ _) (pair_nil _ _)

/-- Three complex radial coordinates produce a fourth-power-zero curvature. -/
theorem curvature_pow_four (L : Module.Dual ℝ (Factor 3) →ₗ[ℝ] V) (t : Fin 3 → ℝ) :
    curvatureLift L t ^ 4 = 0 := by
  rw [curvatureLift_eq,Fin.sum_univ_three]
  exact angle_pairs_cutoff4 _ _ _ (pair_commute _ _ _ _) (pair_commute _ _ _ _)
    (pair_commute _ _ _ _) (pair_nil _ _) (pair_nil _ _) (pair_nil _ _)

theorem curvature_pow_two (L : Module.Dual ℝ (Factor 2) →ₗ[ℝ] V) (t : Fin 2 → ℝ) :
    curvatureLift L t ^ 2 = 2 • (anglePair L t 0 * anglePair L t 1) := by
  rw [curvatureLift_eq,Fin.sum_univ_two]
  exact pair_square_expand _ _ (pair_commute _ _ _ _) (pair_nil _ _) (pair_nil _ _)

theorem curvature_pow_three_explicit (L : Module.Dual ℝ (Factor 3) →ₗ[ℝ] V) (t : Fin 3 → ℝ) :
    curvatureLift L t ^ 3 = 6 • (anglePair L t 0 * anglePair L t 1 * anglePair L t 2) := by
  rw [curvatureLift_eq,Fin.sum_univ_three]
  exact pair_cube_expand _ _ _ (pair_commute _ _ _ _) (pair_commute _ _ _ _)
    (pair_commute _ _ _ _) (pair_nil _ _) (pair_nil _ _) (pair_nil _ _)

end
end PPT.Four.AngularWedgeFactor

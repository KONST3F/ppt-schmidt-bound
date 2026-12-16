import PPT.Four.AngularWedgeVolume

/-! The three-factor model form in exactly the interleaved evaluation basis. -/
namespace PPT.Four.AngularWedgeModel

open PPT.Four.AngularCoordinates PPT.Four.AngularDeterminant
open PPT.Four.AngularWedgeCore PPT.Four.AngularWedgeFactor PPT.Four.AngularWedgeVolume
open ExteriorAlgebra
open scoped BigOperators
noncomputable section

abbrev D := Module.Dual ℝ Parameters
abbrev W := X D

def precompose {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) :
    Module.Dual ℝ B →ₗ[ℝ] Module.Dual ℝ A where
  toFun := fun g => g.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def liftL : Module.Dual ℝ (Factor 3) →ₗ[ℝ] D := precompose (LinearMap.fst _ _ _)
def liftM : Module.Dual ℝ (Factor 3) →ₗ[ℝ] D :=
  precompose ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
def liftR : Module.Dual ℝ (Factor 2) →ₗ[ℝ] D :=
  precompose ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

def thetaL (p : Parameters) : W := thetaLift liftL p.1
def thetaM (p : Parameters) : W := thetaLift liftM p.2.1
def thetaR (p : Parameters) : W := thetaLift liftR p.2.2
def omegaL (p : Parameters) : W := curvatureLift liftL p.1.1
def omegaM (p : Parameters) : W := curvatureLift liftM p.2.1.1
def omegaR (p : Parameters) : W := curvatureLift liftR p.2.2.1

theorem theta_commutes_curvature {n m : Nat}
    (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] D)
    (M : Module.Dual ℝ (Factor m) →ₗ[ℝ] D)
    (p : Factor n) (t : Fin m → ℝ) :
    Commute (thetaLift L p) (curvatureLift M t) := by
  rw [curvatureLift_eq]
  exact Commute.sum_right _ _ _ (fun _ _ => degree_one_pair_commute _ _ _)

theorem curvatures_commute {n m : Nat}
    (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] D)
    (M : Module.Dual ℝ (Factor m) →ₗ[ℝ] D)
    (t : Fin n → ℝ) (s : Fin m → ℝ) :
    Commute (curvatureLift L t) (curvatureLift M s) := by
  rw [curvatureLift_eq,curvatureLift_eq]
  exact Commute.sum_right _ _ _ (fun _ _ =>
    Commute.sum_left _ _ _ (fun _ _ => pair_commute _ _ _ _))

theorem omegaL_nil (p : Parameters) : omegaL p ^ 4 = 0 := curvature_pow_four _ _
theorem omegaM_nil (p : Parameters) : omegaM p ^ 4 = 0 := curvature_pow_four _ _
theorem omegaR_nil (p : Parameters) : omegaR p ^ 3 = 0 := curvature_pow_three _ _

def modelForm (p : Parameters) : W :=
  thetaL p * thetaM p * thetaR p * (omegaL p ^ 3 * omegaM p ^ 3 * omegaR p ^ 2)

private theorem reorder_three {A : Type*} [Ring A] (x y z a b c : A)
    (hya : Commute y a) (hza : Commute z a) (hzb : Commute z b) :
    x*y*z*(a*b*c) = (x*a)*(y*b)*(z*c) := calc
  _ = x*y*(z*a)*b*c := by noncomm_ring
  _ = x*y*(a*z)*b*c := by rw [hza.eq]
  _ = x*(y*a)*(z*b)*c := by noncomm_ring
  _ = x*(a*y)*(b*z)*c := by rw [hya.eq,hzb.eq]
  _ = _ := by noncomm_ring

theorem modelForm_factor (p : Parameters) :
    modelForm p =
      (thetaL p * omegaL p ^ 3) * (thetaM p * omegaM p ^ 3) * (thetaR p * omegaR p ^ 2) :=
  reorder_three _ _ _ _ _ _
    ((theta_commutes_curvature liftM liftL p.2.1 p.1.1).pow_right 3)
    ((theta_commutes_curvature liftR liftL p.2.2 p.1.1).pow_right 3)
    ((theta_commutes_curvature liftR liftM p.2.2 p.2.1.1).pow_right 3)

theorem modelRow_left (p : Parameters) (i : Fin 7) :
    modelRow p (i.castLE (by decide : 7 ≤ 19)) =
      liftL (factorRow p.1.1 ((factorIndex 3).symm i)) := by
  obtain ⟨j,rfl⟩ := (factorIndex 3).surjective i
  have he : ((factorIndex 3) j).castLE (by decide : 7 ≤ 19) = index (Sum.inl j) := rfl
  rw [he,modelRow,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem modelRow_mid (p : Parameters) (i : Fin 7) :
    modelRow p ((i.castLE (by decide : 7 ≤ 12)).natAdd 7) =
      liftM (factorRow p.2.1.1 ((factorIndex 3).symm i)) := by
  obtain ⟨j,rfl⟩ := (factorIndex 3).surjective i
  have he : (((factorIndex 3) j).castLE (by decide : 7 ≤ 12)).natAdd 7 =
      index (Sum.inr (Sum.inl j)) := rfl
  rw [he,modelRow,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem modelRow_right (p : Parameters) (i : Fin 5) :
    modelRow p ((i.natAdd 7).natAdd 7) =
      liftR (factorRow p.2.2.1 ((factorIndex 2).symm i)) := by
  obtain ⟨j,rfl⟩ := (factorIndex 2).surjective i
  have he : (((factorIndex 2) j).natAdd 7).natAdd 7 =
      index (Sum.inr (Sum.inr j)) := rfl
  rw [he,modelRow,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem threeRowProduct_eq (p : Parameters) :
    ιMulti ℝ 19 (modelRow p) = (interleavedFactorProduct liftL p.1.1) *
      (interleavedFactorProduct liftM p.2.1.1) * (interleavedFactorProduct liftR p.2.2.1) := by
  rw [ιMulti_apply,List.ofFn_add (n:=7) (m:=12),List.ofFn_add (n:=7) (m:=5)]
  simp only [modelRow_left,modelRow_mid,modelRow_right,List.prod_append,mul_assoc]
  rfl

theorem modelForm_eq (p : Parameters) :
    modelForm p = 72 • ιMulti ℝ 19 (modelRow p) := by
  rw [modelForm_factor,threeRowProduct_eq]
  simp only [thetaL,thetaM,thetaR,omegaL,omegaM,omegaR,
    factor_three_rows,factor_two_rows]
  norm_num [nsmul_eq_mul]; noncomm_ring

def weightedCurvatureForm (p : Parameters) : W :=
  thetaL p * thetaM p * thetaR p *
    ((-omegaL p + omegaM p + omegaR p)^4 * (omegaL p - omegaM p + omegaR p)^4)

theorem weightedModel_eq (p : Parameters) :
    weightedCurvatureForm p = 80 • modelForm p := by
  have h := PPT.Four.BoxCore.curvature_coeff (omegaL p) (omegaM p) (omegaR p)
    (curvatures_commute liftL liftM p.1.1 p.2.1.1)
    (curvatures_commute liftL liftR p.1.1 p.2.2.1)
    (curvatures_commute liftM liftR p.2.1.1 p.2.2.1) (omegaL_nil p) (omegaM_nil p) (omegaR_nil p)
  rw [weightedCurvatureForm,h,modelForm]
  norm_num [nsmul_eq_mul]; noncomm_ring

end
end PPT.Four.AngularWedgeModel

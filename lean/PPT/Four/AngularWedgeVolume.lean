import PPT.Four.AngularWedgeFactor

/-! Interleaving the two or three radial/phase pairs in the positive model. -/
namespace PPT.Four.AngularWedgeVolume

open PPT.Four.AngularCoordinates PPT.Four.AngularJacobian
open PPT.Four.AngularDeterminant PPT.Four.AngularWedgeCore PPT.Four.AngularWedgeFactor
open ExteriorAlgebra
open scoped BigOperators
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem repeated_two (a b : Fin 2 → V) (i : Fin 2) :
    ι ℝ (b i) * (pair (a 0) (b 0) * pair (a 1) (b 1)) = 0 := by
  fin_cases i
  · simpa [pair,List.ofFn_succ,mul_assoc] using
      (ι_mul_prod_list (R:=ℝ) ![a 0,b 0,a 1,b 1] (1 : Fin 4))
  · simpa [pair,List.ofFn_succ,mul_assoc] using
      (ι_mul_prod_list (R:=ℝ) ![a 0,b 0,a 1,b 1] (3 : Fin 4))

private theorem repeated_three (a b : Fin 3 → V) (i : Fin 3) :
    ι ℝ (b i) * (pair (a 0) (b 0) * pair (a 1) (b 1) * pair (a 2) (b 2)) = 0 := by
  fin_cases i
  · simpa [pair,List.ofFn_succ,mul_assoc] using
      (ι_mul_prod_list (R:=ℝ) ![a 0,b 0,a 1,b 1,a 2,b 2] (1 : Fin 6))
  · simpa [pair,List.ofFn_succ,mul_assoc] using
      (ι_mul_prod_list (R:=ℝ) ![a 0,b 0,a 1,b 1,a 2,b 2] (3 : Fin 6))
  · simpa [pair,List.ofFn_succ,mul_assoc] using
      (ι_mul_prod_list (R:=ℝ) ![a 0,b 0,a 1,b 1,a 2,b 2] (5 : Fin 6))

theorem factor_two (L : Module.Dual ℝ (Factor 2) →ₗ[ℝ] V) (p : Factor 2) :
    thetaLift L p * curvatureLift L p.1 ^ 2 =
      2 • (ι ℝ (L (evalPhase 0)) * (anglePair L p.1 0 * anglePair L p.1 1)) := by
  rw [curvature_pow_two]
  let Q := anglePair L p.1 0 * anglePair L p.1 1
  change AddMonoidHom.mulLeft (thetaLift L p) (2 • Q) = _
  rw [map_nsmul]
  congr 1
  change thetaLift L p * Q = _
  have hv (i : Fin 2) : ι ℝ (L (phaseRow i.succ)) * Q = 0 :=
    repeated_two (fun i => L (radialRow p.1 i)) (fun i => L (phaseRow i.succ)) i
  rw [thetaLift_eq,Fin.sum_univ_two,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,hv,hv]
  simp [Q]

theorem factor_three (L : Module.Dual ℝ (Factor 3) →ₗ[ℝ] V) (p : Factor 3) :
    thetaLift L p * curvatureLift L p.1 ^ 3 =
      6 • (ι ℝ (L (evalPhase 0)) * (anglePair L p.1 0 * anglePair L p.1 1 * anglePair L p.1 2)) := by
  rw [curvature_pow_three_explicit]
  let Q := anglePair L p.1 0 * anglePair L p.1 1 * anglePair L p.1 2
  change AddMonoidHom.mulLeft (thetaLift L p) (6 • Q) = _
  rw [map_nsmul]
  congr 1
  change thetaLift L p * Q = _
  have hv (i : Fin 3) : ι ℝ (L (phaseRow i.succ)) * Q = 0 :=
    repeated_three (fun i => L (radialRow p.1 i)) (fun i => L (phaseRow i.succ)) i
  rw [thetaLift_eq,Fin.sum_univ_three,add_mul,add_mul,add_mul,
       smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,hv,hv,hv]
  simp [Q]

def interleavedFactorProduct {n : Nat} (L : Module.Dual ℝ (Factor n) →ₗ[ℝ] V)
    (t : Fin n → ℝ) : X V :=
  (List.ofFn fun i : Fin (2*n+1) => ι ℝ (L (factorRow t ((factorIndex n).symm i)))).prod

private theorem letters_two (L : Module.Dual ℝ (Factor 2) →ₗ[ℝ] V) (t : Fin 2 → ℝ) :
    (fun i : Fin 5 => ι ℝ (L (factorRow t ((factorIndex 2).symm i)))) =
      ![ι ℝ (L (evalPhase 0)),ι ℝ (L (radialRow t 0)),ι ℝ (L (phaseRow (Fin.succ 0))),
        ι ℝ (L (radialRow t 1)),ι ℝ (L (phaseRow (Fin.succ 1)))] := by
  have h₀ : (factorIndex 2).symm 0 = Sum.inr 0 := (factorIndex 2).symm_apply_apply (Sum.inr 0)
  have h₁ : (factorIndex 2).symm 1 = Sum.inl 0 := (factorIndex 2).symm_apply_apply (Sum.inl 0)
  have h₂ : (factorIndex 2).symm 2 = Sum.inr (Fin.succ 0) :=
    (factorIndex 2).symm_apply_apply (Sum.inr (Fin.succ 0))
  have h₃ : (factorIndex 2).symm 3 = Sum.inl 1 := (factorIndex 2).symm_apply_apply (Sum.inl 1)
  have h₄ : (factorIndex 2).symm 4 = Sum.inr (Fin.succ 1) :=
    (factorIndex 2).symm_apply_apply (Sum.inr (Fin.succ 1))
  funext i
  fin_cases i
  · change ι ℝ (L (factorRow t ((factorIndex 2).symm (0:Fin 5)))) = ι ℝ (L (evalPhase 0))
    rw [h₀]
    simp [factorRow]
  · change ι ℝ (L (factorRow t ((factorIndex 2).symm (1:Fin 5)))) = ι ℝ (L (radialRow t 0))
    rw [h₁]
    rfl
  · change ι ℝ (L (factorRow t ((factorIndex 2).symm (2:Fin 5)))) = ι ℝ (L (phaseRow (Fin.succ 0)))
    rw [h₂]
    rfl
  · change ι ℝ (L (factorRow t ((factorIndex 2).symm (3:Fin 5)))) = ι ℝ (L (radialRow t 1))
    rw [h₃]
    rfl
  · change ι ℝ (L (factorRow t ((factorIndex 2).symm (4:Fin 5)))) = ι ℝ (L (phaseRow (Fin.succ 1)))
    rw [h₄]
    rfl

private theorem letters_three (L : Module.Dual ℝ (Factor 3) →ₗ[ℝ] V) (t : Fin 3 → ℝ) :
    (fun i : Fin 7 => ι ℝ (L (factorRow t ((factorIndex 3).symm i)))) =
      ![ι ℝ (L (evalPhase 0)),ι ℝ (L (radialRow t 0)),ι ℝ (L (phaseRow (Fin.succ 0))),
        ι ℝ (L (radialRow t 1)),ι ℝ (L (phaseRow (Fin.succ 1))),
        ι ℝ (L (radialRow t 2)),ι ℝ (L (phaseRow (Fin.succ 2)))] := by
  have h₀ : (factorIndex 3).symm 0 = Sum.inr 0 := (factorIndex 3).symm_apply_apply (Sum.inr 0)
  have h₁ : (factorIndex 3).symm 1 = Sum.inl 0 := (factorIndex 3).symm_apply_apply (Sum.inl 0)
  have h₂ : (factorIndex 3).symm 2 = Sum.inr (Fin.succ 0) :=
    (factorIndex 3).symm_apply_apply (Sum.inr (Fin.succ 0))
  have h₃ : (factorIndex 3).symm 3 = Sum.inl 1 := (factorIndex 3).symm_apply_apply (Sum.inl 1)
  have h₄ : (factorIndex 3).symm 4 = Sum.inr (Fin.succ 1) :=
    (factorIndex 3).symm_apply_apply (Sum.inr (Fin.succ 1))
  have h₅ : (factorIndex 3).symm 5 = Sum.inl 2 := (factorIndex 3).symm_apply_apply (Sum.inl 2)
  have h₆ : (factorIndex 3).symm 6 = Sum.inr (Fin.succ 2) :=
    (factorIndex 3).symm_apply_apply (Sum.inr (Fin.succ 2))
  funext i
  fin_cases i
  · change ι ℝ (L (factorRow t ((factorIndex 3).symm (0:Fin 7)))) = ι ℝ (L (evalPhase 0))
    rw [h₀]
    simp [factorRow]
  · change ι ℝ (L (factorRow t ((factorIndex 3).symm (1:Fin 7)))) = ι ℝ (L (radialRow t 0))
    rw [h₁]
    rfl
  · change ι ℝ (L (factorRow t ((factorIndex 3).symm (2:Fin 7)))) = ι ℝ (L (phaseRow (Fin.succ 0)))
    rw [h₂]
    rfl
  · change ι ℝ (L (factorRow t ((factorIndex 3).symm (3:Fin 7)))) = ι ℝ (L (radialRow t 1))
    rw [h₃]
    rfl
  · change ι ℝ (L (factorRow t ((factorIndex 3).symm (4:Fin 7)))) = ι ℝ (L (phaseRow (Fin.succ 1)))
    rw [h₄]
    rfl
  · change ι ℝ (L (factorRow t ((factorIndex 3).symm (5:Fin 7)))) = ι ℝ (L (radialRow t 2))
    rw [h₅]
    rfl
  · change ι ℝ (L (factorRow t ((factorIndex 3).symm (6:Fin 7)))) = ι ℝ (L (phaseRow (Fin.succ 2)))
    rw [h₆]
    rfl

theorem factor_two_rows (L : Module.Dual ℝ (Factor 2) →ₗ[ℝ] V) (p : Factor 2) :
    thetaLift L p * curvatureLift L p.1 ^ 2 = 2 • interleavedFactorProduct L p.1 := by
  rw [factor_two,interleavedFactorProduct,letters_two]
  simp [anglePair,pair,List.ofFn_succ,mul_assoc]

theorem factor_three_rows (L : Module.Dual ℝ (Factor 3) →ₗ[ℝ] V) (p : Factor 3) :
    thetaLift L p * curvatureLift L p.1 ^ 3 = 6 • interleavedFactorProduct L p.1 := by
  rw [factor_three,interleavedFactorProduct,letters_three]
  simp [anglePair,pair,List.ofFn_succ,mul_assoc]

end
end PPT.Four.AngularWedgeVolume

import PPT.Four.SmoothExterior
import PPT.Four.BoxCore
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace PPT.Four.ExteriorFTC
open PPT.Four.SmoothExterior
open Algebra.TensorProduct
open MeasureTheory
open scoped TensorProduct BigOperators ENat
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (L : Type*) [AddCommGroup L] [Module ℝ L]

/-- Evaluate a fixed linear functional on the exterior coefficient, retaining the smooth scalar. -/
noncomputable def pairSmooth (J : Wedge L →ₗ[ℝ] ℝ) : Form E L →ₗ[ℝ] Smooth E :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun f w => J w • f)
    (fun f g w => smul_add _ _ _) (fun a f w => smul_comm _ _ _)
    (fun f w z => by rw [map_add,add_smul])
    (fun a f w => by rw [map_smul,smul_assoc]))

@[simp] theorem pairSmooth_tmul (J : Wedge L →ₗ[ℝ] ℝ) (f : Smooth E) (w : Wedge L) :
    pairSmooth E L J (f ⊗ₜ[ℝ] w) = J w • f := rfl

theorem pairSmooth_eval (J : Wedge L →ₗ[ℝ] ℝ) (ω : Form E L) (p : E) :
    (pairSmooth E L J ω).val p = J (evalAt E L p ω) := by
  induction ω using TensorProduct.inductionOn with
  | tmul f w =>
    simp only [pairSmooth_tmul,evalAt_tmul,map_smul]
    change J w * f.val p = f.val p * J w
    exact mul_comm _ _
  | add x y hx hy =>
    simp only [map_add]
    change (pairSmooth E L J x).val p + (pairSmooth E L J y).val p = _
    rw [hx,hy]

theorem pairSmooth_dir (J : Wedge L →ₗ[ℝ] ℝ) (ω : Form E L) (v : E) :
    pairSmooth E L J (dir E L v ω) = dirF E v (pairSmooth E L J ω) := by
  induction ω using TensorProduct.inductionOn with
  | tmul f w => simp only [dir_tmul,pairSmooth_tmul,map_smul]
  | add x y hx hy => simp only [map_add,hx,hy]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem evalAt_ext {ω η : Form E L} (h : ∀ p : E, evalAt E L p ω = evalAt E L p η) : ω=η := by
  classical
  let b := Module.Free.chooseBasis ℝ (Wedge L)
  let e := TensorProduct.equivFinsuppOfBasisRight (M := Smooth E) b
  apply e.injective
  ext j : 1
  apply Subtype.ext
  funext p
  let J := (Finsupp.lapply j).comp b.repr.toLinearMap
  have he (ξ : Form E L) : e ξ j = pairSmooth E L J ξ := by
    induction ξ using TensorProduct.inductionOn with
    | tmul f w =>
      rw [pairSmooth_tmul]
      exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b f w j
    | add x y hx hy =>
      simp only [map_add,Finsupp.add_apply,hx,hy]
  rw [he,he,pairSmooth_eval,pairSmooth_eval,h]

section Box
variable {n : ℕ}
local notation "Eₙ" => (Fin (n+1) → ℝ)
local notation "Lₙ" => (Module.Dual ℝ Eₙ)

def axis (i : Fin (n+1)) : Eₙ := Pi.single i 1

noncomputable def coord (i : Fin (n+1)) : Lₙ := LinearMap.proj i

noncomputable def scalarTop (ω : Form Eₙ Lₙ) : Smooth Eₙ :=
  pairSmooth Eₙ Lₙ (evalWedge axis) ω

noncomputable def scalarFace (ω : Form Eₙ Lₙ) (i : Fin (n+1)) : Smooth Eₙ :=
  (-1:ℝ)^i.val • pairSmooth Eₙ Lₙ (evalWedge (axis ∘ i.succAbove)) ω

noncomputable def scalarFlux (ω : Form Eₙ Lₙ) (p : Eₙ) : Eₙ :=
  fun i => (scalarFace ω i).val p

theorem scalarFlux_smooth (ω : Form Eₙ Lₙ) : ContDiff ℝ (⊤ : ℕ∞) (scalarFlux ω) := by
  rw [contDiff_pi]
  exact fun i => smooth_smooth _ _

theorem evalWedge_basis_left (i : Fin (n+1)) (w : Wedge Lₙ) :
    evalWedge axis (ExteriorAlgebra.ι ℝ (coord i) * w) =
      (-1:ℝ)^i.val * evalWedge (axis ∘ i.succAbove) w := by
  rw [evalWedge_mul_first,Finset.sum_eq_single i]
  · simp [axis,coord]
  · intro j _ hj
    have hh : coord i (axis j) = 0 := by simp [axis,coord,hj.symm]
    rw [hh,mul_zero,zero_mul]
  · simp

theorem scalarTop_extD (ω : Form Eₙ Lₙ) (p : Eₙ) :
    (scalarTop (extD Eₙ Lₙ axis coord ω)).val p =
      ∑ i, fderiv ℝ (fun q => scalarFlux ω q i) p (axis i) := by
  rw [scalarTop,pairSmooth_eval,extD_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,oneForm,evalAt_ofWedge,evalWedge_basis_left]
  rw [← pairSmooth_eval, pairSmooth_dir]
  change (-1:ℝ)^i.val * fderiv ℝ (pairSmooth Eₙ Lₙ (evalWedge (axis ∘ i.succAbove)) ω).val p (axis i) =
    fderiv ℝ (fun q => (-1:ℝ)^i.val * (pairSmooth Eₙ Lₙ (evalWedge (axis ∘ i.succAbove)) ω).val q) p (axis i)
  have hc := (smooth_smooth Eₙ (pairSmooth Eₙ Lₙ (evalWedge (axis ∘ i.succAbove)) ω)).differentiable (by simp) p
  have hd := fderiv_fun_const_smul hc ((-1:ℝ)^i.val)
  rw [show (fun q => (-1:ℝ)^i.val * (pairSmooth Eₙ Lₙ (evalWedge (axis ∘ i.succAbove)) ω).val q) =
      (fun q => (-1:ℝ)^i.val • (pairSmooth Eₙ Lₙ (evalWedge (axis ∘ i.succAbove)) ω).val q) from rfl,hd]
  rfl

theorem scalarTop_extD_divergence (ω : Form Eₙ Lₙ) (p : Eₙ) :
    (scalarTop (extD Eₙ Lₙ axis coord ω)).val p =
      ∑ i, fderiv ℝ (scalarFlux ω) p (axis i) i := by
  rw [scalarTop_extD]
  apply Finset.sum_congr rfl
  intro i _
  have hf := (scalarFlux_smooth ω).differentiable (by simp) p
  let L : Eₙ →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hh := (L.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  exact congrArg (fun G : Eₙ →L[ℝ] ℝ => G (axis i)) hh

theorem scalarTop_extD_integral_zero (a b : Eₙ) (hab : a ≤ b) (ω : Form Eₙ Lₙ)
    (hf : ∀ (i : Fin (n+1)) (x : Fin n → ℝ),
      x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
      scalarFlux ω (Fin.insertNth (α := fun _ => ℝ) i (b i) x) i =
        scalarFlux ω (Fin.insertNth (α := fun _ => ℝ) i (a i) x) i) :
    (∫ p in Set.Icc a b, (scalarTop (extD Eₙ Lₙ axis coord ω)).val p) = 0 := by
  have hD (p : Eₙ) := scalarTop_extD_divergence ω p
  simp_rw [hD]
  apply PPT.Four.BoxCore.zero_flux_box a b hab (scalarFlux ω) (fderiv ℝ (scalarFlux ω))
  · exact (scalarFlux_smooth ω).continuous.continuousOn
  · intro p _
    exact ((scalarFlux_smooth ω).differentiable (by simp) p).hasFDerivAt
  · change IntegrableOn (fun p => ∑ i, fderiv ℝ (scalarFlux ω) p (axis i) i) (Set.Icc a b)
    simp_rw [← hD]
    exact (smooth_smooth Eₙ _).continuous.continuousOn.integrableOn_compact isCompact_Icc
  · exact hf

end Box
end
end PPT.Four.ExteriorFTC


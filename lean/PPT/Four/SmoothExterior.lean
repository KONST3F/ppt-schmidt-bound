import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PPT.Four.SmoothExterior

open scoped TensorProduct ENat
open Algebra.TensorProduct
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Globally smooth real functions on a normed real vector space. -/
noncomputable def smoothAlg : Subalgebra ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f}
  mul_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ (⊤ : ℕ∞) f from hf).mul (show ContDiff ℝ (⊤ : ℕ∞) g from hg)
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ (⊤ : ℕ∞) f from hf).add (show ContDiff ℝ (⊤ : ℕ∞) g from hg)
  algebraMap_mem' := fun r => by
    change ContDiff ℝ (⊤ : ℕ∞) (fun _ : E => r)
    exact contDiff_const

abbrev Smooth := smoothAlg E

theorem smooth_smooth (f : Smooth E) : ContDiff ℝ (⊤ : ℕ∞) (f.val) := by
  have h := f.property
  change ContDiff ℝ (⊤ : ℕ∞) f.val at h
  exact h

noncomputable def dirF (v : E) : Smooth E →ₗ[ℝ] Smooth E where
  toFun := fun f => ⟨fun p => fderiv ℝ f.val p v,
    by change ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f.val p v)
       exact ((smooth_smooth E f).fderiv_right (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    have hf := (smooth_smooth E f).differentiable (by simp) p
    have hg := (smooth_smooth E g).differentiable (by simp) p
    change fderiv ℝ (f.val + g.val) p v = (fderiv ℝ f.val p v) + (fderiv ℝ g.val p v)
    rw [fderiv_add hf hg]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (c • f.val) p v = c • fderiv ℝ f.val p v
    rw [fderiv_const_smul ((smooth_smooth E f).differentiable (by simp) p) c]
    rfl

theorem dirF_apply (v : E) (f : Smooth E) (p : E) :
    (dirF E v f).val p = fderiv ℝ f.val p v := rfl

theorem dirF_one (v : E) : dirF E v 1 = 0 := by
  ext p
  change fderiv ℝ (fun _ : E => (1:ℝ)) p v = 0
  simp

theorem dirF_mul (v : E) (f g : Smooth E) :
    dirF E v (f*g) = dirF E v f * g + f * dirF E v g := by
  ext p
  have hf := (smooth_smooth E f).differentiable (by simp) p
  have hg := (smooth_smooth E g).differentiable (by simp) p
  change fderiv ℝ (f.val * g.val) p v =
    fderiv ℝ f.val p v * g.val p + f.val p * fderiv ℝ g.val p v
  rw [fderiv_mul hf hg]
  simp [mul_comm,add_comm]

theorem dirF_comm (u v : E) (f : Smooth E) :
    dirF E u (dirF E v f) = dirF E v (dirF E u f) := by
  ext p
  have hh : ContDiff ℝ 1 (fderiv ℝ f.val) :=
    (smooth_smooth E f).fderiv_right (by simp)
  have hc := hh.differentiable one_ne_zero p
  have hc2 : ContDiffAt ℝ 2 f.val p :=
    ((smooth_smooth E f).of_le (by simp)).contDiffAt
  have hs := hc2.isSymmSndFDerivAt (by simp) u v
  change fderiv ℝ (fun q => fderiv ℝ f.val q v) p u =
    fderiv ℝ (fun q => fderiv ℝ f.val q u) p v
  simpa [fderiv_clm_apply hc (differentiableAt_const v),
    fderiv_clm_apply hc (differentiableAt_const u)] using hs

variable (L : Type*) [AddCommGroup L] [Module ℝ L]
abbrev Wedge := ExteriorAlgebra ℝ L
abbrev Form := Smooth E ⊗[ℝ] Wedge L

noncomputable def ofScalar : Smooth E →ₐ[ℝ] Form E L :=
  Algebra.TensorProduct.includeLeft

noncomputable def ofWedge : Wedge L →ₐ[ℝ] Form E L :=
  Algebra.TensorProduct.includeRight

noncomputable def dir (v : E) : Form E L →ₗ[ℝ] Form E L :=
  TensorProduct.map (dirF E v) LinearMap.id

theorem dir_tmul (v : E) (f : Smooth E) (w : Wedge L) :
    dir E L v (f ⊗ₜ[ℝ] w) = dirF E v f ⊗ₜ[ℝ] w := by simp [dir]

theorem dir_ofScalar (v : E) (f : Smooth E) :
    dir E L v (ofScalar E L f) = ofScalar E L (dirF E v f) := by
  simp [ofScalar,dir_tmul]

theorem dir_ofWedge (v : E) (w : Wedge L) :
    dir E L v (ofWedge E L w) = 0 := by
  simp [ofWedge,dir_tmul,dirF_one]

theorem dir_mul (v : E) (ω η : Form E L) :
    dir E L v (ω*η) = dir E L v ω * η + ω * dir E L v η := by
  induction ω using TensorProduct.inductionOn with
  | tmul f w =>
    induction η using TensorProduct.inductionOn with
    | tmul g z =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, dir_tmul, dirF_mul,
        TensorProduct.add_tmul]
    | add x y hx hy =>
      simp only [mul_add,map_add,hx,hy]
      abel
  | add x y hx hy =>
    simp only [add_mul,map_add,hx,hy]
    abel

theorem dir_comm (u v : E) (ω : Form E L) :
    dir E L u (dir E L v ω) = dir E L v (dir E L u ω) := by
  induction ω using TensorProduct.inductionOn with
  | tmul f w => simp only [dir_tmul,dirF_comm E u v f]
  | add x y hx hy => simp only [map_add,hx,hy]

noncomputable def smoothEval (p : E) : Smooth E →ₐ[ℝ] ℝ where
  toFun := fun f => f.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

noncomputable def evalAt (p : E) : Form E L →ₐ[ℝ] Wedge L :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℝ (Wedge L)).comp (smoothEval E p))
    (AlgHom.id ℝ (Wedge L)) (fun f w => by
      change Commute (algebraMap ℝ (Wedge L) (f.val p)) w
      exact Algebra.commutes (f.val p) w)

set_option linter.unusedSectionVars false in
@[simp] theorem evalAt_tmul (p : E) (f : Smooth E) (w : Wedge L) :
    evalAt E L p (f ⊗ₜ[ℝ] w) = f.val p • w := by
  rw [evalAt,Algebra.TensorProduct.lift_tmul,Algebra.smul_def]
  rfl

@[simp] theorem evalAt_ofWedge (p : E) (w : Wedge L) :
    evalAt E L p (ofWedge E L w) = w := by
  change evalAt E L p ((1 : Smooth E) ⊗ₜ[ℝ] w) = _
  rw [evalAt_tmul]
  exact one_smul ℝ w

noncomputable def twist : Form E L →ₐ[ℝ] Form E L :=
  Algebra.TensorProduct.map (AlgHom.id ℝ (Smooth E))
    (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℝ L)))

noncomputable def oneForm (l : L) : Form E L :=
  ofWedge E L (ExteriorAlgebra.ι ℝ l)

theorem wedge_left_twist (l : L) (w : Wedge L) :
    ExteriorAlgebra.ι ℝ l * w =
      CliffordAlgebra.involute w * ExteriorAlgebra.ι ℝ l := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r => simpa only [AlgHom.commutes] using (Algebra.commutes r (ExteriorAlgebra.ι ℝ l)).symm
  | add x y hx hy => simp only [mul_add,map_add,add_mul,hx,hy]
  | ι_mul w x hw =>
    have h : ExteriorAlgebra.ι ℝ l * ExteriorAlgebra.ι ℝ x =
          -(ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ l) :=
      eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap l x)
    change ExteriorAlgebra.ι ℝ l * (ExteriorAlgebra.ι ℝ x * w) = _
    rw [← mul_assoc,h,neg_mul,mul_assoc,hw,map_mul,CliffordAlgebra.involute_ι]
    simp only [neg_mul,mul_assoc]

theorem oneForm_left_twist (l : L) (ω : Form E L) :
    oneForm E L l * ω = twist E L ω * oneForm E L l := by
  induction ω using TensorProduct.inductionOn with
  | tmul f w =>
    change ((1:Smooth E) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ l) * (f ⊗ₜ[ℝ] w) = _
    rw [twist,Algebra.TensorProduct.map_tmul]
    change _ = (f ⊗ₜ[ℝ] CliffordAlgebra.involute w) *
      ((1:Smooth E) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ l)
    simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,wedge_left_twist]
  | add x y hx hy => simp only [map_add,add_mul,mul_add,hx,hy]

theorem dir_oneForm (v : E) (l : L) : dir E L v (oneForm E L l) = 0 := dir_ofWedge _ _ _ _

theorem oneForm_anticommutes (l m : L) :
    oneForm E L l * oneForm E L m = -(oneForm E L m * oneForm E L l) := by
  unfold oneForm
  have hh : ExteriorAlgebra.ι ℝ l * ExteriorAlgebra.ι ℝ m =
      -(ExteriorAlgebra.ι ℝ m * ExteriorAlgebra.ι ℝ l) :=
    eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap l m)
  simpa only [map_mul,map_neg] using congrArg (ofWedge E L) hh

section Coords
variable {ι : Type*} [Fintype ι] (v : ι → E) (l : ι → L)

noncomputable def extD : Form E L →ₗ[ℝ] Form E L :=
  ∑ i, (LinearMap.mulLeft ℝ (oneForm E L (l i))).comp (dir E L (v i))

theorem extD_apply (ω : Form E L) :
    extD E L v l ω = ∑ i, oneForm E L (l i) * dir E L (v i) ω := by
  simp [extD]

theorem extD_mul (ω η : Form E L) :
    extD E L v l (ω*η) =
      extD E L v l ω * η + twist E L ω * extD E L v l η := by
  simp only [extD_apply,dir_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc,oneForm_left_twist,mul_assoc]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem extD_extD (ω : Form E L) : extD E L v l (extD E L v l ω) = 0 := by
  classical
  simp only [extD_apply,map_sum,dir_mul,dir_oneForm,zero_mul,zero_add,← mul_assoc]
  let F : ι → ι → Form E L := fun i j =>
    oneForm E L (l i) * oneForm E L (l j) * dir E L (v i) (dir E L (v j) ω)
  change ∑ i, ∑ j, F j i = 0
  rw [Finset.sum_comm]
  have ha (i j : ι) : F j i = -F i j := by
    dsimp [F]
    rw [oneForm_anticommutes E L (l j) (l i),dir_comm E L (v j) (v i)]
    exact map_neg (LinearMap.mulRight ℝ (dir E L (v i) (dir E L (v j) ω))) _
  have he : (∑ i, ∑ j, F i j) = -(∑ i, ∑ j, F i j) := by
    calc
      _ = ∑ i, ∑ j, F j i := Finset.sum_comm
      _ = ∑ i, (-(∑ j, F i j)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_congr rfl (fun j _ => ha i j)).trans (@Finset.sum_neg_distrib ι (Form E L) Finset.univ inferInstance _)
      _ = _ := @Finset.sum_neg_distrib ι (Form E L) Finset.univ inferInstance _
  have h2 : (2 : ℝ) • (∑ i, ∑ j, F i j) = 0 := by
    rw [two_smul]
    calc
      _ = (∑ i, ∑ j, F i j) + -(∑ i, ∑ j, F i j) :=
        congrArg (fun z : Form E L => (∑ i, ∑ j, F i j) + z) he
      _ = 0 := @add_neg_cancel (Form E L) inferInstance _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end Coords
theorem twist_ofScalar (f : Smooth E) : twist E L (ofScalar E L f) = ofScalar E L f := by
  change twist E L (f ⊗ₜ[ℝ] (1 : Wedge L)) = _
  rw [twist,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,map_one]
  rfl

theorem twist_ofWedge (w : Wedge L) :
    twist E L (ofWedge E L w) = ofWedge E L (CliffordAlgebra.involute w) := by
  change twist E L ((1 : Smooth E) ⊗ₜ[ℝ] w) = _
  rw [twist,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
  rfl

theorem twist_oneForm (l : L) : twist E L (oneForm E L l) = -oneForm E L l := by
  unfold oneForm
  rw [twist_ofWedge,CliffordAlgebra.involute_ι,map_neg]

theorem dir_twist (v : E) (ω : Form E L) :
    dir E L v (twist E L ω) = twist E L (dir E L v ω) := by
  induction ω using TensorProduct.inductionOn with
  | tmul f w => simp only [twist,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,dir_tmul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem twist_extD {ι : Type*} [Fintype ι] (v : ι → E) (l : ι → L) (ω : Form E L) :
    twist E L (extD E L v l ω) = -extD E L v l (twist E L ω) := by
  simp only [extD_apply,map_sum,map_mul,twist_oneForm,← dir_twist]
  rw [← (@Finset.sum_neg_distrib ι (Form E L) Finset.univ inferInstance _)]
  apply Finset.sum_congr rfl
  intro i _
  exact map_neg (LinearMap.mulRight ℝ (dir E L (v i) (twist E L ω))) _

theorem commute_ofScalar (f : Smooth E) (ω : Form E L) : Commute (ofScalar E L f) ω := by
  induction ω using TensorProduct.inductionOn with
  | tmul g w =>
    change Commute (f ⊗ₜ[ℝ] (1 : Wedge L)) (g ⊗ₜ[ℝ] w)
    exact Commute.tmul (Commute.all _ _) (Commute.one_left _)
  | add x y hx hy => exact hx.add_right hy

theorem commute_of_twist_fixed {η : Form E L} (hη : twist E L η = η) (ω : Form E L) :
    Commute η ω := by
  induction ω using TensorProduct.inductionOn with
  | tmul f w =>
    have hsplit : f ⊗ₜ[ℝ] w = ofScalar E L f * ofWedge E L w := by
      change _ = (f ⊗ₜ[ℝ] (1 : Wedge L)) * ((1 : Smooth E) ⊗ₜ[ℝ] w)
      simp
    rw [hsplit]
    apply (commute_ofScalar E L f η).symm.mul_right
    clear hsplit
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r =>
      have h := Algebra.commutes r η
      change Commute (algebraMap ℝ (Form E L) r) η at h
      rw [← (ofWedge E L).commutes r] at h
      exact h.symm
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
    | ι_mul w x hw =>
      rw [map_mul]
      apply Commute.mul_right _ hw
      show η * oneForm E L x = oneForm E L x * η
      rw [oneForm_left_twist,hη]
  | add x y hx hy => exact hx.add_right hy

section Pairing
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {m : ℕ}

noncomputable def determinantAlternating (v : Fin m → X) :
    (Module.Dual ℝ X) [⋀^Fin m]→ₗ[ℝ] ℝ :=
  (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) (exteriorPower.ιMulti ℝ m v)).compAlternatingMap
    (exteriorPower.alternatingMapToDual ℝ X m)

@[simp] theorem determinantAlternating_apply (v : Fin m → X) (w : Fin m → Module.Dual ℝ X) :
    determinantAlternating v w = (Matrix.of fun i j => w j (v i)).det := by
  simp [determinantAlternating]

noncomputable def evalWedge (v : Fin m → X) : Wedge (Module.Dual ℝ X) →ₗ[ℝ] ℝ :=
  ExteriorAlgebra.liftAlternating fun k =>
    if h : m = k then h ▸ determinantAlternating v else 0

@[simp] theorem evalWedge_same (v : Fin m → X) (w : Fin m → Module.Dual ℝ X) :
    evalWedge v (ExteriorAlgebra.ιMulti ℝ m w) = (Matrix.of fun i j => w j (v i)).det := by
  simp [evalWedge]

theorem evalWedge_other (v : Fin m → X) {k : ℕ} (h : m ≠ k)
    (w : Fin k → Module.Dual ℝ X) :
    evalWedge v (ExteriorAlgebra.ιMulti ℝ k w) = 0 := by
  simp [evalWedge,h]

theorem evalWedge_mul_first {n : ℕ} (v : Fin (n+1) → X) (l : Module.Dual ℝ X)
    (w : Wedge (Module.Dual ℝ X)) :
    evalWedge v (ExteriorAlgebra.ι ℝ l * w) =
      ∑ i : Fin (n+1), (-1:ℝ)^i.val * l (v i) * evalWedge (v ∘ i.succAbove) w := by
  let LHS := (evalWedge v).comp (LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ l))
  let RHS := ∑ i : Fin (n+1), ((-1:ℝ)^i.val * l (v i)) • evalWedge (v ∘ i.succAbove)
  have he : LHS = RHS := by
    apply ExteriorAlgebra.lhom_ext
    intro k
    ext z : 1
    simp only [LHS,RHS,LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,
      LinearMap.mulLeft_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    have hcons : ExteriorAlgebra.ιMulti ℝ (k+1) (Matrix.vecCons l z) =
        ExteriorAlgebra.ι ℝ l * ExteriorAlgebra.ιMulti ℝ k z := by
      simp only [ExteriorAlgebra.ιMulti_succ_apply,Matrix.cons_val_zero,Matrix.tail_cons]
    rw [← hcons]
    by_cases h : k = n
    · subst k
      simp only [evalWedge_same]
      rw [Matrix.det_succ_column_zero]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.of_apply,Matrix.cons_val_zero,Function.comp_apply]
      rfl
    · have h' : n + 1 ≠ k + 1 := by omega
      rw [evalWedge_other _ h']
      simp only [evalWedge_other _ (Ne.symm h),mul_zero,Finset.sum_const_zero]
  have h := DFunLike.congr_fun he w
  simpa only [LHS,RHS,LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using h

end Pairing
end
end PPT.Four.SmoothExterior


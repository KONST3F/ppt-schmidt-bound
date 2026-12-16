
import PPT.Four.ExteriorPeriod
import PPT.Four.FaceDerivativeData

/-! Exterior differentiation respects a radial-face restriction.
Tangential derivatives of projected coefficients are computed by
algebraic scalar pairings, including pairings through the quotient
by the chosen safe subalgebra. -/
namespace PPT.Four.ExteriorFace

open PPT.Four.AngularCoordinates PPT.Four.FaceCoordinateData
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC
open scoped BigOperators TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 130000

abbrev L := Module.Dual ℝ E
abbrev W := Wedge L
abbrev A := Form E L

def pEval (π : W →ₐ[ℝ] W) (x : E) (ω : A) : W := π (evalAt E L x ω)

def dx (i : Fin 19) : W := ExteriorAlgebra.ι ℝ (coord i)

def FaceSafe (π : W →ₐ[ℝ] W) (S : Subalgebra ℝ W) (j : Fin 19) (a : ℝ) (ω : A) : Prop :=
  ∀ x : E, x j=a → pEval π x ω∈S

def FaceDormant (π : W →ₐ[ℝ] W) (j k : Fin 19) (a : ℝ) (ω : A) : Prop :=
  ∀ x : E, x j=a → ∀ t : ℝ, pEval π (translate x k t) ω=pEval π x ω

private theorem eq_of_duals {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : V} (h : ∀ J : V→ₗ[ℝ] ℝ, J a=J b) : a=b := by
  let B := Module.Free.chooseBasis ℝ V
  apply B.repr.injective
  ext i
  exact h (B.coord i)

private theorem paired_dir (J : W→ₗ[ℝ] ℝ) (ω : A) (x v : E) :
    J (evalAt E L x (dir E L v ω)) = fderiv ℝ (pairSmooth E L J ω).val x v := by
  rw [← pairSmooth_eval,pairSmooth_dir,dirF_apply]

private theorem scalar_differentiable (J : W→ₗ[ℝ] ℝ) (ω : A) :
    Differentiable ℝ (pairSmooth E L J ω).val :=
  (smooth_smooth E _).differentiable (by simp)

theorem faceSafe_dir {π : W →ₐ[ℝ] W} {S : Subalgebra ℝ W} {j i : Fin 19}
    {a : ℝ} {ω : A} (h : FaceSafe π S j a ω) (hi : i≠j) :
    FaceSafe π S j a (dir E L (axis i) ω) := by
  intro x hx
  let K := S.toSubmodule
  change pEval π x (dir E L (axis i) ω) ∈ K
  apply (Submodule.Quotient.mk_eq_zero K).mp
  change K.mkQ (pEval π x (dir E L (axis i) ω))=0
  apply eq_of_duals
  intro J
  let q := J.comp (K.mkQ.comp π.toLinearMap)
  change q (evalAt E L x (dir E L (axis i) ω)) = J 0
  rw [paired_dir,map_zero]
  let f := (pairSmooth E L q ω).val
  have hf (y : E) (hy : y j=x j) : f y=0 := by
    unfold f
    rw [pairSmooth_eval]
    change J (K.mkQ (pEval π y ω))=0
    have H := h y (hy.trans hx)
    have he : K.mkQ (pEval π y ω)=0 := (Submodule.Quotient.mk_eq_zero K).mpr H
    rw [he,map_zero]
  exact fderiv_tangent_zero_of_face f x hi (scalar_differentiable q ω x) hf

theorem faceDormant_dir_zero {π : W →ₐ[ℝ] W} {j k : Fin 19}
    {a : ℝ} {ω : A} (h : FaceDormant π j k a ω) {x : E} (hx : x j=a) :
    pEval π x (dir E L (axis k) ω)=0 := by
  apply eq_of_duals
  intro J
  let q := J.comp π.toLinearMap
  change q (evalAt E L x (dir E L (axis k) ω)) = J 0
  rw [paired_dir,map_zero]
  let f := (pairSmooth E L q ω).val
  have hf (t : ℝ) : f (translate x k t)=f x := by
    unfold f
    rw [pairSmooth_eval,pairSmooth_eval]
    change J (pEval π (translate x k t) ω)=J (pEval π x ω)
    rw [h x hx t]
  exact fderiv_axis_zero_of_constant f x k (scalar_differentiable q ω x) hf

private theorem path_derivative (f : E → ℝ) (x : E) (i : Fin 19) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s => f (translate x i s)) (fderiv ℝ f x (axis i)) 0 := by
  have ht : HasDerivAt (fun s : ℝ => translate x i s) (axis i) 0 := by
    change HasDerivAt (fun s : ℝ => x+s • axis i) (axis i) 0
    have hh := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (axis i))
    simpa only [zero_add,one_smul] using
      (show HasDerivAt (fun s : ℝ => x+s • axis i) (0+(1:ℝ) • axis i) 0 from hh)
  have hz : x=translate x i 0 := by simp [translate]
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht hz

theorem faceDormant_dir {π : W →ₐ[ℝ] W} {j k i : Fin 19}
    {a : ℝ} {ω : A} (h : FaceDormant π j k a ω) (hi : i≠j) :
    FaceDormant π j k a (dir E L (axis i) ω) := by
  intro x hx t
  apply eq_of_duals
  intro J
  let q := J.comp π.toLinearMap
  change q (evalAt E L (translate x k t) (dir E L (axis i) ω)) =
    q (evalAt E L x (dir E L (axis i) ω))
  rw [paired_dir,paired_dir]
  let f := (pairSmooth E L q ω).val
  have hf := scalar_differentiable q ω
  have h₁ := path_derivative f (translate x k t) i (hf _)
  have h₂ := path_derivative f x i (hf x)
  have he (r : ℝ) : f (translate (translate x k t) i r)=f (translate x i r) := by
    have H : translate (translate x k t) i r=translate (translate x i r) k t := by
      unfold translate; abel
    rw [H]
    unfold f
    rw [pairSmooth_eval,pairSmooth_eval]
    change J (pEval π (translate (translate x i r) k t) ω) = J (pEval π (translate x i r) ω)
    have hh : translate x i r j = a := by
      simpa [translate,Ne.symm hi] using hx
    rw [h (translate x i r) hh t]
  rw [funext he] at h₁
  exact h₁.unique h₂

private theorem pEval_D (π : W →ₐ[ℝ] W) (x : E) (ω : A) :
    pEval π x (PhaseConnection.D ω) =
      ∑ i : Fin 19, π (dx i)*pEval π x (dir E L (axis i) ω) := by
  unfold pEval PhaseConnection.D
  rw [extD_apply]
  simp only [map_sum,map_mul,oneForm,evalAt_ofWedge,dx]

theorem D_faceSafe {π : W →ₐ[ℝ] W} {S : Subalgebra ℝ W} {j k : Fin 19}
    {a : ℝ} {ω : A} (h : FaceSafe π S j a ω) (hd : FaceDormant π j k a ω)
    (hj : π (dx j)=0) (hgen : ∀ i, i≠j → i≠k → π (dx i)∈S) :
    FaceSafe π S j a (PhaseConnection.D ω) := by
  intro x hx
  rw [pEval_D]
  apply S.sum_mem
  intro i _
  by_cases hji : i=j
  · subst i
    rw [hj,zero_mul]
    exact S.zero_mem
  by_cases hki : i=k
  · subst i
    rw [faceDormant_dir_zero hd hx,mul_zero]
    exact S.zero_mem
  exact S.mul_mem (hgen i hji hki) (faceSafe_dir h hji x hx)

theorem D_faceDormant {π : W →ₐ[ℝ] W} {j k : Fin 19}
    {a : ℝ} {ω : A} (hd : FaceDormant π j k a ω)
    (hj : π (dx j)=0) : FaceDormant π j k a (PhaseConnection.D ω) := by
  intro x hx t
  rw [pEval_D,pEval_D]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hji : i=j
  · subst i
    rw [hj,zero_mul,zero_mul]
  · rw [faceDormant_dir hd hji x hx t]

theorem D_ofScalar_faceSafe {π : W →ₐ[ℝ] W} {S : Subalgebra ℝ W} {j k : Fin 19}
    {a : ℝ} {f : Smooth E}
    (hd : ∀ x : E, x j=a → ∀ t, f.val (translate x k t)=f.val x)
    (hj : π (dx j)=0) (hgen : ∀ i, i≠j → i≠k → π (dx i)∈S) :
    FaceSafe π S j a (PhaseConnection.D (PhaseConnection.Fsc f)) := by
  have h₁ : FaceSafe π S j a (PhaseConnection.Fsc f) := by
    intro x _
    unfold pEval
    rw [PhaseConnection.eval_Fsc,AlgHom.commutes]
    exact S.algebraMap_mem _
  have h₂ : FaceDormant π j k a (PhaseConnection.Fsc f) := by
    intro x hx t
    unfold pEval
    rw [PhaseConnection.eval_Fsc,PhaseConnection.eval_Fsc,hd x hx t]
  exact D_faceSafe h₁ h₂ hj hgen


/-- Both conditions used by the radial boundary argument: pointwise
support in the safe subalgebra and independence of the unused phase. -/
structure FaceData (π : W →ₐ[ℝ] W) (S : Subalgebra ℝ W) (j k : Fin 19) (a : ℝ) (ω : A) : Prop where
  safe : FaceSafe π S j a ω
  dormant : FaceDormant π j k a ω

namespace FaceData
variable {π : W →ₐ[ℝ] W} {S : Subalgebra ℝ W} {j k : Fin 19} {a : ℝ} {ω η : A}

theorem one : FaceData π S j k a 1 := by
  constructor
  · intro x _
    simp [pEval]
  · intro x _ t
    simp [pEval]

theorem zero : FaceData π S j k a 0 := by
  constructor
  · intro x _
    simp [pEval]
  · intro x _ t
    simp [pEval]

protected theorem add (h : FaceData π S j k a ω) (g : FaceData π S j k a η) :
    FaceData π S j k a (ω+η) := by
  constructor
  · intro x hx
    simpa only [pEval,map_add] using S.add_mem (h.safe x hx) (g.safe x hx)
  · intro x hx t
    simp only [pEval,map_add]
    rw [show π (evalAt E L (translate x k t) ω) = π (evalAt E L x ω) from h.dormant x hx t,
      show π (evalAt E L (translate x k t) η) = π (evalAt E L x η) from g.dormant x hx t]

protected theorem sub (h : FaceData π S j k a ω) (g : FaceData π S j k a η) :
    FaceData π S j k a (ω-η) := by
  constructor
  · intro x hx
    simpa only [pEval,map_sub] using S.sub_mem (h.safe x hx) (g.safe x hx)
  · intro x hx t
    simp only [pEval,map_sub]
    rw [show π (evalAt E L (translate x k t) ω) = π (evalAt E L x ω) from h.dormant x hx t,
      show π (evalAt E L (translate x k t) η) = π (evalAt E L x η) from g.dormant x hx t]

protected theorem mul (h : FaceData π S j k a ω) (g : FaceData π S j k a η) :
    FaceData π S j k a (ω*η) := by
  constructor
  · intro x hx
    simpa only [pEval,map_mul] using S.mul_mem (h.safe x hx) (g.safe x hx)
  · intro x hx t
    simp only [pEval,map_mul]
    rw [show π (evalAt E L (translate x k t) ω) = π (evalAt E L x ω) from h.dormant x hx t,
      show π (evalAt E L (translate x k t) η) = π (evalAt E L x η) from g.dormant x hx t]

theorem listProd (l : List A) (h : ∀ ω ∈ l, FaceData π S j k a ω) :
    FaceData π S j k a l.prod := by
  induction l with
  | nil => exact one
  | cons ω t ih =>
    exact (h ω (List.mem_cons_self ..)).mul (ih fun η hη=>h η (List.mem_cons_of_mem _ hη))

theorem finsetSum {ι : Type*} (T : Finset ι) (w : ι→A)
    (h : ∀ i∈T, FaceData π S j k a (w i)) :
    FaceData π S j k a (∑ i∈T, w i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun b hb=>h b (Finset.mem_insert_of_mem hb))

protected theorem D (h : FaceData π S j k a ω)
    (hj : π (dx j)=0) (hgen : ∀ i, i≠j → i≠k → π (dx i)∈S) :
    FaceData π S j k a (PhaseConnection.D ω) :=
  ⟨D_faceSafe h.safe h.dormant hj hgen,D_faceDormant h.dormant hj⟩

theorem scalar {f : Smooth E}
    (hd : ∀ x : E, x j=a → ∀ t, f.val (translate x k t) = f.val x) :
    FaceData π S j k a (PhaseConnection.Fsc f) := by
  constructor
  · intro x _
    unfold pEval
    rw [PhaseConnection.eval_Fsc,AlgHom.commutes]
    exact S.algebraMap_mem _
  · intro x hx t
    unfold pEval
    rw [PhaseConnection.eval_Fsc,PhaseConnection.eval_Fsc,hd x hx t]

theorem scalarCovector {f : Smooth E} (i : Fin 19)
    (hd : ∀ x : E, x j=a → ∀ t, f.val (translate x k t)=f.val x)
    (hz : i=k → ∀ x : E, x j=a → f.val x=0)
    (hj : π (dx j)=0) (hgen : ∀ l, l≠j → l≠k → π (dx l)∈S) :
    FaceData π S j k a (PhaseConnection.Fsc f * oneForm E L (coord i)) := by
  have he (x : E) :
      pEval π x (PhaseConnection.Fsc f * oneForm E L (coord i)) =
        algebraMap ℝ W (f.val x)*π (dx i) := by
    unfold pEval
    rw [map_mul,map_mul,PhaseConnection.eval_Fsc,AlgHom.commutes,oneForm,evalAt_ofWedge]
    rfl
  constructor
  · intro x hx
    rw [he]
    by_cases hji : i=j
    · subst i
      rw [hj,mul_zero]
      exact S.zero_mem
    by_cases hki : i=k
    · rw [hz hki x hx,map_zero,zero_mul]
      exact S.zero_mem
    exact S.mul_mem (S.algebraMap_mem _) (hgen i hji hki)
  · intro x hx t
    rw [he,he,hd x hx t]

theorem phaseCorrection {u v c b : Smooth E} {conn : A}
    (hU : FaceData π S j k a (PhaseConnection.Fsc u))
    (hV : FaceData π S j k a (PhaseConnection.Fsc v))
    (hC : FaceData π S j k a (PhaseConnection.Fsc c))
    (hB : FaceData π S j k a (PhaseConnection.Fsc b))
    (hconn : FaceData π S j k a conn)
    (hj : π (dx j)=0) (hgen : ∀ i, i≠j → i≠k → π (dx i)∈S) :
    FaceData π S j k a (PhaseConnection.phaseCorrection u v c b conn) := by
  unfold PhaseConnection.phaseCorrection
  exact (hC.mul ((hU.mul (hV.D hj hgen)).sub (hV.mul (hU.D hj hgen)))).sub (hB.mul hconn)

end FaceData

/-- The subalgebra of forms fixed by the second restriction. -/
def fixedSubalgebra (ρ : W→ₐ[ℝ] W) : Subalgebra ℝ W where
  carrier := {w | ρ w=w}
  mul_mem' := by
    intro x y hx hy
    change ρ (x*y)=x*y
    rw [map_mul,hx,hy]
  add_mem' := by
    intro x y hx hy
    change ρ (x+y)=x+y
    rw [map_add,hx,hy]
  algebraMap_mem' := ρ.commutes
  one_mem' := map_one ρ
  zero_mem' := map_zero ρ

theorem faceSafe_fixed_iff (π ρ : W→ₐ[ℝ] W) (j : Fin 19) (a : ℝ) (ω : A) :
    FaceSafe π (fixedSubalgebra ρ) j a ω ↔
      ∀ x : E, x j=a → ρ (pEval π x ω)=pEval π x ω := Iff.rfl

end
end PPT.Four.ExteriorFace


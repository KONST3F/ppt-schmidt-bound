
import PPT.Four.PhaseConnection
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! Exterior differentiation commutes with translations at the level
of pointwise evaluations. Scalar pairings reduce the claim to the
ordinary Fréchet derivative, avoiding any coordinates on the exterior
algebra. -/
namespace PPT.Four.ExteriorPeriod

open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC
open scoped BigOperators TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 130000

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup L] [Module ℝ L]

def EvalPeriodic (v : E) (ω : Form E L) : Prop :=
  ∀ x, evalAt E L (x+v) ω=evalAt E L x ω

private theorem eq_of_duals {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : V} (h : ∀ J : V→ₗ[ℝ] ℝ, J a=J b) : a=b := by
  let B := Module.Free.chooseBasis ℝ V
  apply B.repr.injective
  ext i
  exact h (B.coord i)

private theorem fderiv_add_periodic {f : E → ℝ} {v : E}
    (h : ∀ x, f (x+v)=f x) (x : E) (hf : DifferentiableAt ℝ f (x+v)) :
    fderiv ℝ f (x+v)=fderiv ℝ f x := by
  have ht : HasFDerivAt (fun y:E => y+v) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const v
  have hh := (hf.hasFDerivAt.comp x ht).fderiv
  change fderiv ℝ (fun y:E => f (y+v)) x =
    (fderiv ℝ f (x+v)).comp (ContinuousLinearMap.id ℝ E) at hh
  rw [funext h,ContinuousLinearMap.comp_id] at hh
  exact hh.symm

namespace EvalPeriodic

variable {v : E} {ω η : Form E L}

theorem zero : EvalPeriodic v (0:Form E L) := by intro x; simp
theorem one : EvalPeriodic v (1:Form E L) := by intro x; simp

protected theorem add (h : EvalPeriodic v ω) (g : EvalPeriodic v η) :
    EvalPeriodic v (ω+η) := by
  intro x
  simp only [map_add,h x,g x]

protected theorem sub (h : EvalPeriodic v ω) (g : EvalPeriodic v η) :
    EvalPeriodic v (ω-η) := by
  intro x
  simp only [map_sub,h x,g x]

protected theorem neg (h : EvalPeriodic v ω) : EvalPeriodic v (-ω) := by
  rw [← zero_sub ω]
  exact zero.sub h

protected theorem mul (h : EvalPeriodic v ω) (g : EvalPeriodic v η) :
    EvalPeriodic v (ω*η) := by
  intro x
  simp only [map_mul,h x,g x]

theorem ofScalar {f : Smooth E} (h : ∀ x : E, f.val (x+v)=f.val x) :
    EvalPeriodic v (SmoothExterior.ofScalar E L f) := by
  intro x
  change evalAt E L (x+v) (f ⊗ₜ[ℝ] 1)=evalAt E L x (f ⊗ₜ[ℝ] 1)
  simp only [evalAt_tmul,h x]

theorem ofWedge (w : Wedge L) : EvalPeriodic v (SmoothExterior.ofWedge E L w) := by
  intro x
  simp only [evalAt_ofWedge]

theorem list_prod (ws : List (Form E L)) (h : ∀ ω ∈ ws, EvalPeriodic v ω) :
    EvalPeriodic v ws.prod := by
  induction ws with
  | nil => exact one
  | cons ω ws ih =>
    exact (h ω (List.mem_cons_self ..)).mul (ih fun η hη=>h η (List.mem_cons_of_mem _ hη))

theorem finset_sum {ι : Type*} (S : Finset ι) (w : ι→Form E L)
    (h : ∀ i∈S, EvalPeriodic v (w i)) :
    EvalPeriodic v (∑ i∈S, w i) := by
  intro x
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun i hi=>h i hi x)

protected theorem dir (h : EvalPeriodic v ω) (w : E) :
    EvalPeriodic v (SmoothExterior.dir E L w ω) := by
  intro x
  apply eq_of_duals
  intro J
  let f := pairSmooth E L J ω
  have hf (p : E) : f.val (p+v)=f.val p := by
    unfold f
    rw [pairSmooth_eval,pairSmooth_eval,h p]
  have hd : DifferentiableAt ℝ f.val (x+v) :=
    (smooth_smooth E f).differentiable (by simp) (x+v)
  rw [← pairSmooth_eval,← pairSmooth_eval,pairSmooth_dir,dirF_apply,dirF_apply]
  exact congrArg (fun A : E→L[ℝ] ℝ => A w) (fderiv_add_periodic hf x hd)

protected theorem extD {ι : Type*} [Fintype ι] (h : EvalPeriodic v ω)
    (w : ι→E) (l : ι→L) : EvalPeriodic v (SmoothExterior.extD E L w l ω) := by
  rw [extD_apply]
  apply finset_sum
  intro i _
  exact (ofWedge (ExteriorAlgebra.ι ℝ (l i))).mul (h.dir (w i))

end EvalPeriodic

section Box
variable {n : ℕ}
local notation "Eₙ" => (Fin (n+1)→ℝ)
local notation "Lₙ" => (Module.Dual ℝ Eₙ)
local notation "Aₙ" => (Form Eₙ Lₙ)

theorem eval_periodic_D {v : Eₙ} {ω : Aₙ} (h : EvalPeriodic v ω) :
    EvalPeriodic v (PhaseConnection.D ω) :=
  h.extD axis coord

theorem eval_periodic_Fsc {v : Eₙ} {f : Smooth Eₙ} (h : ∀ x : Eₙ, f.val (x+v)=f.val x) :
    EvalPeriodic (L:=Lₙ) v (PhaseConnection.Fsc f) :=
  EvalPeriodic.ofScalar h

theorem eval_periodic_phaseCorrection {v₀ : Eₙ} {u v c b : Smooth Eₙ} {conn : Aₙ}
    (hu : ∀ x : Eₙ, u.val (x+v₀)=u.val x) (hv : ∀ x : Eₙ, v.val (x+v₀)=v.val x)
    (hc : ∀ x : Eₙ, c.val (x+v₀)=c.val x) (hb : ∀ x : Eₙ, b.val (x+v₀)=b.val x)
    (hconn : EvalPeriodic v₀ conn) : EvalPeriodic v₀ (PhaseConnection.phaseCorrection u v c b conn) := by
  have hU := eval_periodic_Fsc hu
  have hV := eval_periodic_Fsc hv
  have hC := eval_periodic_Fsc hc
  have hB := eval_periodic_Fsc hb
  unfold PhaseConnection.phaseCorrection
  exact (hC.mul ((hU.mul (eval_periodic_D hV)).sub (hV.mul (eval_periodic_D hU)))).sub (hB.mul hconn)

end Box
end
end PPT.Four.ExteriorPeriod


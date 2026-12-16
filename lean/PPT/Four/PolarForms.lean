import PPT.Four.ExteriorGrading
import PPT.Four.PhaseConnection
import PPT.Four.AngularCoordinates
import PPT.Four.AngularWedgeFactor
import PPT.Four.AngularWedgeEvaluation
import PPT.Four.AngularForms
import Mathlib.Tactic.FinCases

namespace PPT.Four.PolarForms
open AngularCoordinates AngularForms Angles
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.PhaseConnection
open scoped ENat BigOperators
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

abbrev L := Module.Dual ℝ E
abbrev A := Form E L

def radialL : E →L[ℝ] (Fin 3→ℝ) :=
  ContinuousLinearMap.fst ℝ _ _ ∘L (ContinuousLinearMap.fst ℝ _ _ ∘L chart.toContinuousLinearMap)

def radialM : E →L[ℝ] (Fin 3→ℝ) :=
  ContinuousLinearMap.fst ℝ _ _ ∘L (ContinuousLinearMap.fst ℝ _ _ ∘L
  (ContinuousLinearMap.snd ℝ _ _ ∘L chart.toContinuousLinearMap))

def radialR : E →L[ℝ] (Fin 2→ℝ) :=
  ContinuousLinearMap.fst ℝ _ _ ∘L (ContinuousLinearMap.snd ℝ _ _ ∘L
  (ContinuousLinearMap.snd ℝ _ _ ∘L chart.toContinuousLinearMap))

def smoothWeight {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (j : Fin (m+1)) : Smooth E :=
  ⟨fun x => (amp (r x) j)^2, by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => (amp (r x) j)^2)
    exact (((amp_smooth j).of_le (by simp)).comp r.contDiff).pow 2⟩

def thetaSum {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19) : A :=
  ∑ j, Fsc (smoothWeight r j) * oneForm E L (coord (ι j))

def θL : A := thetaSum radialL leftP
def θM : A := thetaSum radialM midP
def θR : A := thetaSum radialR rightP

def θ (i : Fin 3) : A := if i=0 then θL else if i=1 then θM else θR

@[simp] theorem θ_zero : θ 0 = θL := by simp [θ]
@[simp] theorem θ_one : θ 1 = θM := by simp [θ]
@[simp] theorem θ_two : θ 2 = θR := by simp [θ]

theorem D_oneForm (l : L) : D (oneForm E L l) = 0 := by
  simp only [D,extD_apply,dir_oneForm,mul_zero,Finset.sum_const_zero]

theorem thetaSum_odd {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19) :
    twist E L (thetaSum r ι) = -thetaSum r ι := by
  unfold thetaSum
  rw [map_sum,← @Finset.sum_neg_distrib (Fin (m+1)) A Finset.univ inferInstance _]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,Fsc,twist_ofScalar,twist_oneForm]
  exact map_neg (LinearMap.mulLeft ℝ (ofScalar E L (smoothWeight r j))) _

theorem θ_odd (i : Fin 3) : twist E L (θ i) = -θ i := by
  fin_cases i
  · exact thetaSum_odd radialL leftP
  · exact thetaSum_odd radialM midP
  · exact thetaSum_odd radialR rightP

theorem thetaSum_eval {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19)
    (x : E) :
    evalAt E L x (thetaSum r ι) =
      ExteriorAlgebra.ι ℝ (∑ j, (amp (r x) j)^2 • coord (ι j)) := by
  simp only [thetaSum,map_sum,map_mul,eval_Fsc,oneForm,evalAt_ofWedge, map_smul,
    ← Algebra.smul_def,smoothWeight]

theorem thetaSum_derivative {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19)
    (x : E) :
    evalAt E L x (D (thetaSum r ι)) =
      ∑ j, ExteriorAlgebra.ι ℝ (de x (smoothWeight r j)) * ExteriorAlgebra.ι ℝ (coord (ι j)) := by
  simp only [thetaSum,map_sum,D_mul_Fsc]
  apply Finset.sum_congr rfl
  intro j _
  rw [D_oneForm,mul_zero,add_zero,map_mul,eval_D_Fsc]
  simp only [oneForm,evalAt_ofWedge]

theorem de_radial {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (j : Fin (m+1)) (x : E) :
    de x (smoothWeight r j) = (fderiv ℝ (fun t => (amp t j)^2) (r x)).toLinearMap.comp r.toLinearMap := by
  have ha := ((amp_smooth j).pow 2).differentiable (by simp) (r x)
  change (fderiv ℝ ((fun t => (amp t j)^2) ∘ r) x).toLinearMap = _
  rw [(ha.hasFDerivAt.comp x r.hasFDerivAt).fderiv]
  rfl

theorem theta_eval (i : Fin 3) (x : E) : evalAt E L x (θ i) =
    ExteriorAlgebra.ι ℝ ((AngularForms.theta (chart x) i).comp chart.toLinearMap) := by
  let G (i : Fin 3) := (AngularForms.theta (chart x) i).comp chart.toLinearMap
  have hL : (∑ j : Fin 4, (amp (radialL x) j)^2 • coord (leftP j)) = G 0 := by
    refine LinearMap.ext (fun v => ?_)
    simp only [G, LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply]
    change _ = AngularForms.theta (chart x) 0 (chart v)
    simp [theta,AngularForms.theta,projectL,radialL,coord]
  have hM : (∑ j : Fin 4, (amp (radialM x) j)^2 • coord (midP j)) = G 1 := by
    refine LinearMap.ext (fun v => ?_)
    simp only [G, LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply]
    change _ = AngularForms.theta (chart x) 1 (chart v)
    simp [AngularForms.theta,projectM,radialM,coord]
  have hR : (∑ j : Fin 3, (amp (radialR x) j)^2 • coord (rightP j)) = G 2 := by
    refine LinearMap.ext (fun v => ?_)
    simp only [G, LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply]
    change _ = AngularForms.theta (chart x) 2 (chart v)
    simp [AngularForms.theta,projectR,radialR,coord]
  fin_cases i
  · change evalAt E L x (θ 0) = ExteriorAlgebra.ι ℝ (G 0)
    rw [θ_zero,θL,thetaSum_eval,hL]
  · change evalAt E L x (θ 1) = ExteriorAlgebra.ι ℝ (G 1)
    rw [θ_one,θM,thetaSum_eval,hM]
  · change evalAt E L x (θ 2) = ExteriorAlgebra.ι ℝ (G 2)
    rw [θ_two,θR,thetaSum_eval,hR]

theorem evalD_theta_boxes (x : E) :
    evalAt E L x (D θL) = AngularWedgeEvaluation.omegaBoxL x ∧
    evalAt E L x (D θM) = AngularWedgeEvaluation.omegaBoxM x ∧
    evalAt E L x (D θR) = AngularWedgeEvaluation.omegaBoxR x := by
  constructor
  · rw [θL,thetaSum_derivative]
    unfold AngularWedgeEvaluation.omegaBoxL AngularWedgeFactor.curvatureLift
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [de_radial]
    rfl
  · constructor
    · rw [θM,thetaSum_derivative]
      unfold AngularWedgeEvaluation.omegaBoxM AngularWedgeFactor.curvatureLift
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [de_radial]
      rfl
    · rw [θR,thetaSum_derivative]
      unfold AngularWedgeEvaluation.omegaBoxR AngularWedgeFactor.curvatureLift
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [de_radial]
      rfl

theorem eval_theta_boxes (x : E) :
    evalAt E L x θL = AngularWedgeEvaluation.thetaBoxL x ∧
    evalAt E L x θM = AngularWedgeEvaluation.thetaBoxM x ∧
    evalAt E L x θR = AngularWedgeEvaluation.thetaBoxR x := by
  constructor
  · rw [← θ_zero,theta_eval]
    rfl
  · constructor
    · rw [← θ_one,theta_eval]
      rfl
    · rw [← θ_two,theta_eval]
      rfl

def thetaRel {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19) : A :=
  ∑ j, Fsc (smoothWeight r j) * oneForm E L (coord (ι j)-coord (ι 0))

theorem thetaRel_identity {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19) :
    thetaRel r ι = thetaSum r ι - oneForm E L (coord (ι 0)) := by
  apply evalAt_ext E L
  intro x
  rw [thetaRel,map_sum,map_sub (evalAt E L x),thetaSum_eval]
  simp only [map_mul,eval_Fsc,oneForm,evalAt_ofWedge,← Algebra.smul_def,smoothWeight]
  simp only [← map_smul (ExteriorAlgebra.ι ℝ),← map_sum (ExteriorAlgebra.ι ℝ),← map_sub (ExteriorAlgebra.ι ℝ)]
  congr 1
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,amp_sq_sum,one_mul]

theorem thetaRel_D_eq {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19) :
    D (thetaRel r ι) = D (thetaSum r ι) := by
  rw [thetaRel_identity,map_sub,D_oneForm]
  exact @sub_zero A inferInstance _

theorem thetaRel_evalD {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19)
    (x : E) : evalAt E L x (D (thetaRel r ι)) =
      ∑ j, ExteriorAlgebra.ι ℝ (de x (smoothWeight r j)) *
        ExteriorAlgebra.ι ℝ (coord (ι j)-coord (ι 0)) := by
  simp only [thetaRel,map_sum,D_mul_Fsc]
  apply Finset.sum_congr rfl
  intro j _
  rw [D_oneForm,mul_zero,add_zero,map_mul,eval_D_Fsc]
  simp only [oneForm,evalAt_ofWedge]

end
end PPT.Four.PolarForms


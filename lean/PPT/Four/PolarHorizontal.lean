import PPT.Four.PolarForms
import PPT.Four.PolarScheduleCore
import PPT.Four.CutoffGrade
import PPT.Four.AngularHorizontal
import PPT.Four.PolarPhaseConnection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

namespace PPT.Four.PolarHorizontal
open AngularCoordinates AngularGauge AngularHorizontal PolarForms PolarIncidence PolarSchedule Angles
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.PhaseConnection PPT.Four.ExteriorGrading
open scoped ENat BigOperators
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

def gaugeU (R : FrameMat) (e : Components) : Smooth E :=
  ⟨fun x => (gauge R e x).re, by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => (gauge R e x).re)
    exact (Complex.reCLM.contDiff.comp (gauge_smooth R e)).of_le le_top⟩

def gaugeV (R : FrameMat) (e : Components) : Smooth E :=
  ⟨fun x => (gauge R e x).im, by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => (gauge R e x).im)
    exact (Complex.imCLM.contDiff.comp (gauge_smooth R e)).of_le le_top⟩

def connectionRelBool (b : Bool) : A :=
  if b then thetaRel radialL leftP-thetaRel radialM midP+thetaRel radialR rightP
  else -thetaRel radialL leftP+thetaRel radialM midP+thetaRel radialR rightP
def connectionRel (e : Components) : A := connectionRelBool e.1

def thetaCov (x : E) (i : Fin 3) : L := (AngularForms.theta (chart x) i).comp chart.toLinearMap

def connCov (b : Bool) (x : E) : L :=
  if b then thetaCov x 0-thetaCov x 1+thetaCov x 2
  else -thetaCov x 0+thetaCov x 1+thetaCov x 2

theorem connCov_apply (b : Bool) (x v : E) :
    connCov b x v = phaseConnection b x v := by
  cases b <;>
    simp [connCov,thetaCov,phaseConnection,phaseWeight,phaseSelect] <;> ring

theorem eval_connection (x : E) (e : Components) :
    evalAt E L x (connection e) = ExteriorAlgebra.ι ℝ (connCov e.1 x) := by
  cases h : e.1 <;> simp only [connection,connectionBool,connCov,h,Bool.false_eq_true,
    ↓reduceIte,map_add,map_sub,map_neg (evalAt E L x),map_neg (ExteriorAlgebra.ι ℝ),
    ← θ_zero,← θ_one,← θ_two,theta_eval,thetaCov]

theorem D_connectionRel (e : Components) : D (connectionRel e) = D (connection e) := by
  cases h : e.1 <;> simp only [connectionRel,connectionRelBool,connection,connectionBool,h,
    Bool.false_eq_true,↓reduceIte,map_add,map_sub,map_neg (D (n:=18)),thetaRel_D_eq,θL,θM,θR]

theorem eval_connectionRel (x : E) (e : Components) :
    evalAt E L x (connectionRel e) =
      ExteriorAlgebra.ι ℝ (connCov e.1 x-(gaugePhase e.1).toLinearMap) := by
  unfold connectionRel connectionRelBool
  have hL : evalAt E L x (thetaRel radialL leftP) =
      ExteriorAlgebra.ι ℝ (thetaCov x 0-ExteriorFTC.coord (leftP 0)) := by
    rw [thetaRel_identity,map_sub,oneForm,evalAt_ofWedge,← θL,← θ_zero,theta_eval,map_sub]
    rfl
  have hM : evalAt E L x (thetaRel radialM midP) =
      ExteriorAlgebra.ι ℝ (thetaCov x 1-ExteriorFTC.coord (midP 0)) := by
    rw [thetaRel_identity,map_sub,oneForm,evalAt_ofWedge,← θM,← θ_one,theta_eval,map_sub]
    rfl
  have hR : evalAt E L x (thetaRel radialR rightP) =
      ExteriorAlgebra.ι ℝ (thetaCov x 2-ExteriorFTC.coord (rightP 0)) := by
    rw [thetaRel_identity,map_sub,oneForm,evalAt_ofWedge,← θR,← θ_two,theta_eval,map_sub]
    rfl
  cases h : e.1 <;>
    simp only [Bool.false_eq_true,↓reduceIte,map_add,map_neg (evalAt E L x),map_sub,hL,hM,hR,connCov] <;>
    simp [gaugePhase,phaseAtZero,ExteriorFTC.coord] <;> abel

def alternativeCorrection (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (e : Components) : A :=
  phaseCorrection (gaugeU R e) (gaugeV R e) (smoothAmp R h e) (smoothChi R h e) (connectionRel e)

theorem eval_phaseCorrection (u v c b : Smooth E) (x : E) (ω : A) (l : L)
    (hω : evalAt E L x ω = ExteriorAlgebra.ι ℝ l) :
    evalAt E L x (phaseCorrection u v c b ω) =
      ExteriorAlgebra.ι ℝ (c.val x • (u.val x • de x v-v.val x • de x u)-b.val x • l) := by
  simp only [phaseCorrection,map_sub (evalAt E L x),map_mul,eval_Fsc,eval_D_Fsc,hω,← Algebra.smul_def]
  simp only [← map_smul (ExteriorAlgebra.ι ℝ),← map_sub (ExteriorAlgebra.ι ℝ)]

theorem de_Re_Im (F : E→ℂ) (x v : E) (hf : DifferentiableAt ℝ F x) :
    fderiv ℝ (fun y => (F y).re) x v=(fderiv ℝ F x v).re ∧
    fderiv ℝ (fun y => (F y).im) x v=(fderiv ℝ F x v).im := by
  constructor
  · have hs := (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hs v
  · have hs := (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hs v

theorem raw_gauge_correction_equal (R : FrameMat)
    (h : ∀ p : E, ∃ e, boxComponents R e p≠0) (e : Components) :
    cutoffCorrection R h connection e = alternativeCorrection R h e := by
  apply evalAt_ext E L
  intro x
  have hR := eval_phaseCorrection (smoothU R e) (smoothV R e) (smoothAmp R h e) (smoothChi R h e)
    x (connection e) (connCov e.1 x) (eval_connection x e)
  have hG := eval_phaseCorrection (gaugeU R e) (gaugeV R e) (smoothAmp R h e) (smoothChi R h e)
    x (connectionRel e) (connCov e.1 x - (gaugePhase e.1).toLinearMap) (eval_connectionRel x e)
  refine hR.trans (Eq.trans ?_ hG.symm)
  apply congrArg (ExteriorAlgebra.ι ℝ)
  apply LinearMap.ext
  intro v
  have hdR := de_Re_Im (raw R e) x v ((raw_smooth R e).differentiable (by simp) x)
  have hdG := de_Re_Im (gauge R e) x v ((gauge_smooth R e).differentiable (by simp) x)
  change (smoothAmp R h e).val x *
    ((raw R e x).re * fderiv ℝ (fun y => (raw R e y).im) x v
      -(raw R e x).im * fderiv ℝ (fun y => (raw R e y).re) x v) -
    (smoothChi R h e).val x * connCov e.1 x v =
    (smoothAmp R h e).val x *
    ((gauge R e x).re * fderiv ℝ (fun y => (gauge R e y).im) x v
      -(gauge R e x).im * fderiv ℝ (fun y => (gauge R e y).re) x v) -
    (smoothChi R h e).val x * (connCov e.1 x v-gaugePhase e.1 v)
  rw [hdR.1,hdR.2,hdG.1,hdG.2,connCov_apply]
  have hc : (smoothChi R h e).val x=(smoothAmp R h e).val x*Complex.normSq (raw R e x) := by
    exact ((box_cutoff_patch R h).cancellation e x).symm
  have he := cutoff_gauge_identity R e x v ((smoothChi R h e).val x) ((smoothAmp R h e).val x) hc
  unfold numerator at he
  linear_combination -he

theorem weight_horizontal {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (j : Fin (m+1)) (x : E)
    (hr : ∀ (i : Fin 3) (s : ℝ), r (x+s • vertical i)=r x) :
    de x (smoothWeight r j) ∈ H := by
  apply de_orthogonal_of_invariant
  · exact (smooth_smooth E _).differentiable (by simp) x
  · intro i s
    change (amp (r (x+s • vertical i)) j)^2 = (amp (r x) j)^2
    rw [hr i s]

theorem relative_grade {m : ℕ} (r : E→L[ℝ] (Fin m→ℝ)) (ι : Fin (m+1)→Fin 19)
    (x : E) (hp : ∀ j, ExteriorFTC.coord (ι j)-ExteriorFTC.coord (ι 0)∈H)
    (hr : ∀ (i : Fin 3) (s : ℝ), r (x+s • vertical i)=r x) :
    AtGrade x H 1 (thetaRel r ι) ∧ AtGrade x H 2 (D (thetaRel r ι)) := by
  constructor
  · unfold thetaRel
    exact AtGrade.sum _ _ (fun j _ => AtGrade.scalar_mul (smoothWeight r j) (AtGrade.oneForm (hp j)))
  · unfold AtGrade
    rw [thetaRel_evalD]
    exact Submodule.sum_mem _ (fun j _ => wedgeSpan_mul (wedgeSpan_ι (weight_horizontal r j x hr))
      (wedgeSpan_ι (hp j)))

theorem left_rad_invariant (x : E) (i : Fin 3) (s : ℝ) : radialL (x+s • vertical i)=radialL x := by
  change (chart (x+s • vertical i)).1.1=(chart x).1.1
  rw [chart_vertical_shift]
  rfl
theorem mid_rad_invariant (x : E) (i : Fin 3) (s : ℝ) : radialM (x+s • vertical i)=radialM x := by
  change (chart (x+s • vertical i)).2.1.1=(chart x).2.1.1
  rw [chart_vertical_shift]
  rfl
theorem right_rad_invariant (x : E) (i : Fin 3) (s : ℝ) : radialR (x+s • vertical i)=radialR x := by
  change (chart (x+s • vertical i)).2.2.1=(chart x).2.2.1
  rw [chart_vertical_shift]
  rfl

theorem basic_relative_grade (x : E) :
    (AtGrade x H 1 (thetaRel radialL leftP) ∧ AtGrade x H 2 (D (thetaRel radialL leftP))) ∧
    (AtGrade x H 1 (thetaRel radialM midP) ∧ AtGrade x H 2 (D (thetaRel radialM midP))) ∧
    (AtGrade x H 1 (thetaRel radialR rightP) ∧ AtGrade x H 2 (D (thetaRel radialR rightP))) :=
  ⟨relative_grade radialL leftP x leftPhaseDiff_mem (left_rad_invariant x),
   relative_grade radialM midP x midPhaseDiff_mem (mid_rad_invariant x),
   relative_grade radialR rightP x rightPhaseDiff_mem (right_rad_invariant x)⟩

theorem theta_derivative_grade (x : E) :
    AtGrade x H 2 (D θL) ∧ AtGrade x H 2 (D θM) ∧ AtGrade x H 2 (D θR) := by
  obtain ⟨hl,hm,hr⟩ := basic_relative_grade x
  exact ⟨by simpa only [thetaRel_D_eq,θL] using hl.2,
    by simpa only [thetaRel_D_eq,θM] using hm.2,
    by simpa only [thetaRel_D_eq,θR] using hr.2⟩

theorem connectionRel_grade (x : E) (e : Components) :
    AtGrade x H 1 (connectionRel e) ∧ AtGrade x H 2 (D (connectionRel e)) := by
  obtain ⟨hl,hm,hr⟩ := basic_relative_grade x
  cases h : e.1
  · have hh := AtGrade.add (AtGrade.add (AtGrade.neg hl.1) hm.1) hr.1
    have hh' := AtGrade.add (AtGrade.add (AtGrade.neg hl.2) hm.2) hr.2
    exact ⟨by simpa only [connectionRel,connectionRelBool,h,Bool.false_eq_true,↓reduceIte] using hh,
      by simpa only [connectionRel,connectionRelBool,h,Bool.false_eq_true,↓reduceIte,map_add,map_neg (D (n:=18))] using hh'⟩
  · have hh := AtGrade.add (AtGrade.sub hl.1 hm.1) hr.1
    have hh' := AtGrade.add (AtGrade.sub hl.2 hm.2) hr.2
    exact ⟨by simpa only [connectionRel,connectionRelBool,h,↓reduceIte] using hh,
      by simpa only [connectionRel,connectionRelBool,h,↓reduceIte,map_add,map_sub] using hh'⟩

theorem cutoff_coeff_vertical (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (x : E) (e : Components) (i : Fin 3) (s : ℝ) :
    (smoothChi R h e).val (x+s • vertical i) = (smoothChi R h e).val x ∧
    (smoothAmp R h e).val (x+s • vertical i) = (smoothAmp R h e).val x := by
  have hx : x+s • vertical i =
    boxShift x (if i=0 then s else 0) (if i=1 then s else 0) (if i=2 then s else 0) := by
    apply chart.injective
    rw [chart_vertical_shift,boxShift,chart.apply_symm_apply]
  rw [hx,smoothChi_apply,smoothChi_apply,smoothAmp_apply,smoothAmp_apply]
  exact box_cutoff_shift R x _ _ _ e

theorem cutoff_coeff_grade (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (x : E) (e : Components) :
    de x (smoothChi R h e) ∈ H ∧ de x (smoothAmp R h e) ∈ H := by
  constructor
  · exact de_orthogonal_of_invariant _ x ((smooth_smooth E _).differentiable (by simp) x)
      (fun i s => (cutoff_coeff_vertical R h x e i s).1)
  · exact de_orthogonal_of_invariant _ x ((smooth_smooth E _).differentiable (by simp) x)
      (fun i s => (cutoff_coeff_vertical R h x e i s).2)

theorem cutoff_grade (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (x : E) (e : Components) :
    AtGrade x H 2 (D (connection e)) ∧ AtGrade x H 1 (cutoffCorrection R h connection e) ∧
    AtGrade x H 2 (cutoffCurvature R h connection e) := by
  obtain ⟨ha,hb⟩ := connectionRel_grade x e
  have hc : AtGrade x H 2 (D (connection e)) := by rwa [D_connectionRel] at hb
  obtain ⟨hchi,hamp⟩ := cutoff_coeff_grade R h x e
  have hu : de x (gaugeU R e)∈H := gauge_re_de_mem R e x
  have hv : de x (gaugeV R e)∈H := gauge_im_de_mem R e x
  have hα : AtGrade x H 1 (alternativeCorrection R h e) := AtGrade.phaseCorrection hu hv ha
  have hDα : AtGrade x H 2 (D (alternativeCorrection R h e)) := AtGrade.D_phaseCorrection hu hv hamp hchi ha hb
  refine ⟨hc, ?_, ?_⟩
  · rwa [raw_gauge_correction_equal]
  · rw [cutoffCurvature,raw_gauge_correction_equal]
    exact AtGrade.add hc hDα

theorem connection_odd (e : Components) : twist E L (connection e) = -connection e := by
  have hn (a : A) : twist E L (-a) = -twist E L a := map_neg (twist E L) a
  have hL : twist E L θL=-θL := θ_odd 0
  have hM : twist E L θM=-θM := θ_odd 1
  have hR : twist E L θR=-θR := θ_odd 2
  cases h : e.1 <;> simp only [connection,connectionBool,h,Bool.false_eq_true,↓reduceIte,
    map_add,map_sub,hn,hL,hM,hR] <;> abel

theorem cutoff_even_closed (R : FrameMat) (h : ∀ p : E, ∃ e, boxComponents R e p≠0)
    (e : Components) :
    IsEvenClosed (D (connection e)) ∧ IsEvenClosed (cutoffCurvature R h connection e) := by
  have hκ := even_closed_D_of_odd (connection e) (connection_odd e)
  have hβ : twist E L (cutoffCorrection R h connection e) = - cutoffCorrection R h connection e :=
    twist_phaseCorrection _ _ _ _ _ (connection_odd e)
  have hdβ := even_closed_D_of_odd _ hβ
  refine ⟨hκ,?_⟩
  unfold cutoffCurvature
  exact ⟨by rw [map_add,hκ.1,hdβ.1],by rw [map_add,hκ.2,hdβ.2,add_zero]⟩

end
end PPT.Four.PolarHorizontal


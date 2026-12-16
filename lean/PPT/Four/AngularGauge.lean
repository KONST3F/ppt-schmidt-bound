
import PPT.Four.AngularCoordinates
import PPT.Four.PolarIncidence
import PPT.Four.AngularForms

/-!
# The scalar phase gauge of the d=4 incidence sections

Fixing the first phase of each factor to zero gives linear phase
differences with no singular branch of a complex argument. The
nonzero-section connection is the gauge connection plus the constant
linear phase differential; its horizontal complement extends with the
usual smooth cutoff.
-/

namespace PPT.Four.AngularGauge
open scoped BigOperators ComplexConjugate
open PPT.Four.Angles PPT.Four.PolarIncidence
open PPT.Four.AngularCoordinates
open Filter
noncomputable section

abbrev P := PolarIncidence.Parameters

def phaseWeight (a : Bool) (s t u : ℝ) :=
  u-phaseSelect s t a+phaseSelect s t (!a)

theorem phase_conj_eq (z : ℝ) : conj (phase z) = phase (-z) := by
  unfold phase
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring_nf

theorem section_weight (R : FrameMat) (q : P) (s t u : ℝ) (e : Bool × QB) :
    sectionValue R (shift q s t u) e =
      phase (phaseWeight e.1 s t u)*sectionValue R q e := by
  rw [section_phase,phase_conj_eq,← phase_add,← phase_add]
  unfold phaseWeight
  congr 2

def centerFactor {n : ℕ} (p : PolarIncidence.Factor n) : PolarIncidence.Factor n :=
  addFactor p (-(p.2 0))

def center (p : P) : P :=
  (centerFactor p.1,centerFactor p.2.1,centerFactor p.2.2)

@[simp] theorem centerFactor_shift {n : ℕ} (p : PolarIncidence.Factor n) (s : ℝ) :
    centerFactor (addFactor p s) = centerFactor p := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    change p.2 i+s+ -(p.2 0+s) = p.2 i+ -(p.2 0)
    ring

theorem center_shift (p : P) (s t u : ℝ) :
    center (shift p s t u)=center p := by simp [center,shift]

def phaseAtZero (b : Bool) : E →L[ℝ] ℝ :=
  if b then ContinuousLinearMap.proj (midP 0) else ContinuousLinearMap.proj (leftP 0)

def gaugePhase (b : Bool) : E →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (rightP 0) - phaseAtZero b + phaseAtZero (!b)

theorem gaugePhase_apply (b : Bool) (x : E) :
    gaugePhase b x = phaseWeight b ((chart x).1.2 0) ((chart x).2.1.2 0) ((chart x).2.2.2 0) := by
  cases b <;> simp [gaugePhase,phaseWeight,phaseAtZero,phaseSelect]

def raw (R : FrameMat) (e : Bool × QB) (x : E) := sectionValue R (chart x) e

def gauge (R : FrameMat) (e : Bool × QB) (x : E) := sectionValue R (center (chart x)) e

theorem gauge_as_rotation (R : FrameMat) (e : Bool × QB) (x : E) :
    gauge R e x = phase (-(gaugePhase e.1 x))*raw R e x := by
  let p := chart x
  change sectionValue R (shift p (-(p.1.2 0)) (-(p.2.1.2 0)) (-(p.2.2.2 0))) e =
    phase (-(gaugePhase e.1 x))*sectionValue R p e
  rw [section_weight,gaugePhase_apply]
  congr 2
  cases e.1 <;> simp [p,phaseWeight,phaseSelect] <;> ring

theorem raw_as_rotation (R : FrameMat) (e : Bool × QB) (x : E) :
    raw R e x=phase (gaugePhase e.1 x)*gauge R e x := by
  rw [gauge_as_rotation,← mul_assoc,← phase_add,add_neg_cancel]
  simp [phase]

theorem raw_smooth (R : FrameMat) (e : Bool × QB) : ContDiff ℝ ⊤ (raw R e) :=
  (section_smooth R e).comp chart.contDiff

theorem gauge_smooth (R : FrameMat) (e : Bool × QB) : ContDiff ℝ ⊤ (gauge R e) := by
  simp only [show gauge R e=fun x => phase (-(gaugePhase e.1 x))*raw R e x from
    funext (gauge_as_rotation R e)]
  exact (phase_smooth.comp (gaugePhase e.1).contDiff.neg).mul (raw_smooth R e)

def vertical (i : Fin 3) : E := chart.symm (AngularForms.vertical i)

theorem chart_vertical_shift (x : E) (i : Fin 3) (s : ℝ) :
    chart (x+s • vertical i) =
      shift (chart x) (if i=0 then s else 0) (if i=1 then s else 0)
        (if i=2 then s else 0) := by
  rw [map_add,map_smul,vertical,chart.apply_symm_apply]
  fin_cases i <;>
    ext j <;> simp [AngularForms.vertical,shift,addFactor,Pi.smul_apply,smul_eq_mul]

theorem gauge_vertical (R : FrameMat) (e : Bool × QB) (x : E) (i : Fin 3) (s : ℝ) :
    gauge R e (x+s • vertical i)=gauge R e x := by
  unfold gauge
  rw [chart_vertical_shift,center_shift]

theorem gauge_fderiv_vertical (R : FrameMat) (e : Bool × QB) (x : E) (i : Fin 3) :
    fderiv ℝ (gauge R e) x (vertical i)=0 := by
  let v := vertical i
  let lin := fun s : ℝ => x+s • v
  have hl : HasDerivAt lin v 0 := by
    simpa only [lin,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hg : HasFDerivAt (gauge R e) (fderiv ℝ (gauge R e) x) (lin 0) := by
    change HasFDerivAt (gauge R e) (fderiv ℝ (gauge R e) x) (x+0 • v)
    rw [zero_smul,add_zero]
    exact ((gauge_smooth R e).differentiable (by simp) x).hasFDerivAt
  have hd := hg.comp_hasDerivAt 0 hl
  have he : gauge R e ∘ lin = fun _ => gauge R e x := funext (fun t => gauge_vertical R e x i t)
  rw [he] at hd
  exact hd.unique (hasDerivAt_const 0 (gauge R e x))

theorem gauge_chain (R : FrameMat) (e : Bool × QB) (x v : E) :
    fderiv ℝ (raw R e) x v =
      phase (gaugePhase e.1 x)*(fderiv ℝ (gauge R e) x v+
        Complex.I*gauge R e x*(gaugePhase e.1 v:ℂ)) := by
  let lam := gaugePhase e.1
  let G := gauge R e
  let ζ := fun u => phase (lam u)
  have hc := (phase_derivative (lam x)).hasFDerivAt.comp x lam.hasFDerivAt
  have hg := ((gauge_smooth R e).differentiable (by simp) x).hasFDerivAt
  have he : (phase ∘ lam)*G=raw R e :=
    funext (fun u => (raw_as_rotation R e u).symm)
  have hh := hc.mul hg
  rw [he] at hh
  rw [hh.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,smul_eq_mul]
  change ζ x*fderiv ℝ G x v +
      G x*((lam v:ℂ)*(ζ x*Complex.I)) = ζ x*(fderiv ℝ G x v+Complex.I*G x*(lam v:ℂ))
  ring

def numerator (z d : ℂ) : ℝ := z.re*d.im-z.im*d.re

theorem numerator_im (z d : ℂ) : numerator z d=(conj z*d).im := by
  unfold numerator
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem numerator_rotation (φ t : ℝ) (z d : ℂ) :
    numerator (phase φ*z) (phase φ*(d+Complex.I*z*(t:ℂ))) =
      numerator z d+Complex.normSq z*t := by
  have hζ : conj (phase φ)*phase φ=1 := by
    rw [phase_conj_eq,← phase_add,neg_add_cancel]
    simp [phase]
  have hz : conj z*z=(Complex.normSq z:ℂ) := by rw [mul_comm,Complex.mul_conj]
  have h :
      conj (phase φ*z)*(phase φ*(d+Complex.I*z*(t:ℂ))) =
        conj z*d+Complex.I*(Complex.normSq z:ℂ)*(t:ℂ) := by
    rw [map_mul]
    linear_combination
      (conj z*(d+Complex.I*z*(t:ℂ)))*hζ+(Complex.I*(t:ℂ))*hz
  rw [numerator_im,numerator_im,h,Complex.add_im]
  simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_add,sub_zero]

theorem numerator_gauge (R : FrameMat) (e : Bool × QB) (x v : E) :
    numerator (raw R e x) (fderiv ℝ (raw R e) x v) =
      numerator (gauge R e x) (fderiv ℝ (gauge R e) x v)+
        Complex.normSq (gauge R e x)*gaugePhase e.1 v := by
  rw [gauge_chain,raw_as_rotation R e x]
  exact numerator_rotation _ _ _ _

theorem normSq_gauge (R : FrameMat) (e : Bool × QB) (x : E) :
    Complex.normSq (raw R e x) = Complex.normSq (gauge R e x) := by
  rw [raw_as_rotation R e x,Complex.normSq_mul,Complex.normSq_eq_norm_sq,norm_phase,one_pow,one_mul]

/-- The nonzero connection written without choosing a branch of arg. -/
theorem normalized_numerator_gauge (R : FrameMat) (e : Bool × QB) (x v : E)
    (h : raw R e x ≠ 0) :
    numerator (raw R e x) (fderiv ℝ (raw R e) x v) / Complex.normSq (raw R e x) =
      numerator (gauge R e x) (fderiv ℝ (gauge R e) x v) / Complex.normSq (gauge R e x) +
        gaugePhase e.1 v := by
  have hn := (Complex.normSq_pos.mpr h).ne'
  rw [normSq_gauge] at hn
  rw [numerator_gauge,normSq_gauge]
  field_simp [hn]

/-- The three original angular connection terms combined with this
section's exact character weights. -/
def phaseConnection (b : Bool) (x v : E) :=
  let p := chart x
  let w := chart v
  phaseWeight b (AngularForms.theta p 0 w) (AngularForms.theta p 1 w)
    (AngularForms.theta p 2 w)

theorem phaseConnection_vertical (b : Bool) (x : E) (i : Fin 3) :
    phaseConnection b x (vertical i)=gaugePhase b (vertical i) := by
  unfold phaseConnection
  rw [gaugePhase_apply,vertical,chart.apply_symm_apply]
  simp only [AngularForms.theta_vertical]
  fin_cases i <;> cases b <;> norm_num [AngularForms.vertical,phaseWeight,phaseSelect]

/-- Cancellation algebra for a globally smooth cutoff realization:
`χ = ψ |F|²` holds even at F=0. -/
theorem cutoff_gauge_identity (R : FrameMat) (e : Bool × QB) (x v : E) (χ ψ : ℝ)
    (hχ : χ=ψ*Complex.normSq (raw R e x)) :
    χ*phaseConnection e.1 x v-ψ*numerator (raw R e x) (fderiv ℝ (raw R e) x v) =
      χ*(phaseConnection e.1 x v-gaugePhase e.1 v)-
        ψ*numerator (gauge R e x) (fderiv ℝ (gauge R e) x v) := by
  rw [numerator_gauge,← normSq_gauge]
  linear_combination (gaugePhase e.1 v)*hχ

theorem cutoff_vertical_zero (R : FrameMat) (e : Bool × QB) (x : E) (i : Fin 3) (χ ψ : ℝ)
    (hχ : χ=ψ*Complex.normSq (raw R e x)) :
    χ*phaseConnection e.1 x (vertical i)-
      ψ*numerator (raw R e x) (fderiv ℝ (raw R e) x (vertical i))=0 := by
  rw [cutoff_gauge_identity R e x (vertical i) χ ψ hχ,phaseConnection_vertical,
    gauge_fderiv_vertical,sub_self]
  simp [numerator]


end
end PPT.Four.AngularGauge


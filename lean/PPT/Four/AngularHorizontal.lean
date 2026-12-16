
import PPT.Four.AngularGauge
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The exact sixteen-dimensional covector space after removing the
three independent common phase directions. -/
namespace PPT.Four.AngularHorizontal
open PPT.Four.AngularCoordinates PPT.Four.AngularGauge
noncomputable section

def K : Submodule ℝ E := Submodule.span ℝ (Set.range vertical)
def H : Submodule ℝ (Module.Dual ℝ E) := K.dualAnnihilator

theorem vertical_mem (i : Fin 3) : vertical i ∈ K :=
  Submodule.subset_span (Set.mem_range_self i)

theorem mem_H_iff (d : Module.Dual ℝ E) : d ∈ H ↔ ∀ i, d (vertical i)=0 := by
  constructor
  · intro hd i
    exact (Submodule.mem_dualAnnihilator d).mp hd _ (vertical_mem i)
  · intro hd
    apply (Submodule.mem_dualAnnihilator d).mpr
    have hh : K ≤ d.ker := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨i,rfl⟩ := hv
      exact LinearMap.mem_ker.mpr (hd i)
    intro w hw
    exact LinearMap.mem_ker.mp (hh hw)

theorem vertical_independent : LinearIndependent ℝ vertical := by
  apply PPT.Four.Horizontal.independent_of_vertical_duals vertical
    (fun i => (AngularForms.theta 0 i).comp chart.toLinearEquiv.toLinearMap)
  intro i j
  change AngularForms.theta 0 i (chart (vertical j)) = _
  rw [vertical,chart.apply_symm_apply,AngularForms.theta_vertical]

theorem finrank_H : Module.finrank ℝ H=16 := by
  have hK : Module.finrank ℝ K=3 := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range vertical))=3
    rw [finrank_span_eq_card vertical_independent,Fintype.card_fin]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  change Module.finrank ℝ K+Module.finrank ℝ H=Module.finrank ℝ E at h
  rw [hK,Module.finrank_pi,Fintype.card_fin] at h
  omega

theorem finrank_H_le : Module.finrank ℝ H≤16 := finrank_H.le

/-- Scalar fderiv at a point annihilates each vertical direction if
the function is constant on its translated lines through the point. -/
theorem de_orthogonal_of_invariant (f : E → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x)
    (h : ∀ (i : Fin 3) (s : ℝ), f (x+s • vertical i)=f x) :
    (fderiv ℝ f x).toLinearMap ∈ H := by
  apply (mem_H_iff _).mpr
  intro i
  let v := vertical i
  let lin := fun s : ℝ => x+s • v
  have hl : HasDerivAt lin v 0 := by
    simpa only [lin,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt f (fderiv ℝ f x) (lin 0) := by
    change HasFDerivAt f (fderiv ℝ f x) (x+0 • v)
    rw [zero_smul,add_zero]
    exact hf.hasFDerivAt
  have hx := hd.comp_hasDerivAt 0 hl
  have hh : f ∘ lin=fun _ => f x := funext (fun t => h i t)
  rw [hh] at hx
  exact hx.unique (hasDerivAt_const 0 (f x))

theorem leftP_vertical (j : Fin 4) (i : Fin 3) :
    vertical i (leftP j)=if i=0 then 1 else 0 := by
  rw [← chart_left_phase (vertical i) j,vertical,chart.apply_symm_apply]
  by_cases h : i=0 <;> simp [AngularForms.vertical,h]

theorem midP_vertical (j : Fin 4) (i : Fin 3) :
    vertical i (midP j)=if i=1 then 1 else 0 := by
  rw [← chart_mid_phase (vertical i) j,vertical,chart.apply_symm_apply]
  by_cases h : i=1 <;> simp [AngularForms.vertical,h]

theorem rightP_vertical (j : Fin 3) (i : Fin 3) :
    vertical i (rightP j)=if i=2 then 1 else 0 := by
  rw [← chart_right_phase (vertical i) j,vertical,chart.apply_symm_apply]
  by_cases h : i=2 <;> simp [AngularForms.vertical,h]

def coord (j : Fin 19) : Module.Dual ℝ E := LinearMap.proj j

theorem leftPhaseDiff_mem (j : Fin 4) :
    (coord (leftP j)-coord (leftP 0):Module.Dual ℝ E)∈H := by
  apply (mem_H_iff _).mpr
  intro i
  change vertical i (leftP j)-vertical i (leftP 0)=0
  rw [leftP_vertical,leftP_vertical,sub_self]

theorem midPhaseDiff_mem (j : Fin 4) :
    (coord (midP j)-coord (midP 0):Module.Dual ℝ E)∈H := by
  apply (mem_H_iff _).mpr
  intro i
  change vertical i (midP j)-vertical i (midP 0)=0
  rw [midP_vertical,midP_vertical,sub_self]

theorem rightPhaseDiff_mem (j : Fin 3) :
    (coord (rightP j)-coord (rightP 0):Module.Dual ℝ E)∈H := by
  apply (mem_H_iff _).mpr
  intro i
  change vertical i (rightP j)-vertical i (rightP 0)=0
  rw [rightP_vertical,rightP_vertical,sub_self]

theorem gauge_re_de_mem (R : FrameMat) (e : Bool × QB) (x : E) :
    (fderiv ℝ (fun y => (gauge R e y).re) x).toLinearMap ∈ H := by
  apply de_orthogonal_of_invariant
  · exact ((Complex.reCLM.contDiff.comp (gauge_smooth R e)).differentiable (by simp)) x
  · intro i s
    rw [gauge_vertical]

theorem gauge_im_de_mem (R : FrameMat) (e : Bool × QB) (x : E) :
    (fderiv ℝ (fun y => (gauge R e y).im) x).toLinearMap ∈ H := by
  apply de_orthogonal_of_invariant
  · exact ((Complex.imCLM.contDiff.comp (gauge_smooth R e)).differentiable (by simp)) x
  · intro i s
    rw [gauge_vertical]

end
end PPT.Four.AngularHorizontal


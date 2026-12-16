import PPT.Four.SmoothExterior
import PPT.Four.ExteriorFTC
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace PPT.Four.PhaseConnection
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC
open scoped BigOperators TensorProduct Topology
noncomputable section

variable {n : ℕ}
local notation "Eₙ" => (Fin (n+1) → ℝ)
local notation "Lₙ" => (Module.Dual ℝ Eₙ)
local notation "Wₙ" => (Wedge Lₙ)
local notation "Aₙ" => (Form Eₙ Lₙ)

noncomputable def Fsc (f : Smooth Eₙ) : Aₙ := ofScalar Eₙ Lₙ f
noncomputable def D : Aₙ →ₗ[ℝ] Aₙ := extD Eₙ Lₙ axis coord
noncomputable def de (p : Eₙ) (f : Smooth Eₙ) : Lₙ := (fderiv ℝ f.val p).toLinearMap

theorem eval_Fsc (p : Eₙ) (f : Smooth Eₙ) :
    evalAt Eₙ Lₙ p (Fsc f) = algebraMap ℝ Wₙ (f.val p) := by
  change evalAt Eₙ Lₙ p (f ⊗ₜ[ℝ] 1) = _
  rw [evalAt_tmul,Algebra.algebraMap_eq_smul_one]

theorem de_basis (p : Eₙ) (f : Smooth Eₙ) :
    de p f = ∑ i, (fderiv ℝ f.val p (axis i)) • coord i := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  have hx : (∑ i, x i • axis i) = x := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [axis]
    · intro i _ hi
      simp [axis,hi.symm]
    · simp
  nth_rw 1 [← hx]
  simp [de,map_sum,coord,mul_comm]

theorem eval_D_Fsc (p : Eₙ) (f : Smooth Eₙ) :
    evalAt Eₙ Lₙ p (D (Fsc f)) = ExteriorAlgebra.ι ℝ (de p f) := by
  simp only [D,extD_apply,map_sum,map_mul,Fsc,dir_ofScalar,oneForm,evalAt_ofWedge]
  have h (i : Fin (n+1)) :
      ExteriorAlgebra.ι ℝ (coord i) * evalAt Eₙ Lₙ p (ofScalar Eₙ Lₙ (dirF Eₙ (axis i) f)) =
      (fderiv ℝ f.val p (axis i)) • ExteriorAlgebra.ι ℝ (coord i) := by
    change ExteriorAlgebra.ι ℝ (coord i) * evalAt Eₙ Lₙ p (Fsc (dirF Eₙ (axis i) f)) = _
    rw [eval_Fsc,dirF_apply,← Algebra.commutes,← Algebra.smul_def]
  simp_rw [h]
  rw [de_basis,map_sum]
  simp only [map_smul]

theorem D_mul_Fsc (f : Smooth Eₙ) (ω : Aₙ) : D (Fsc f * ω) =
    D (Fsc f) * ω + Fsc f * D ω := by
  rw [D,extD_mul]
  rw [Fsc,twist_ofScalar]

theorem D_D (ω : Aₙ) : D (D ω) = 0 := extD_extD Eₙ Lₙ axis coord ω

theorem eval_phase_connection_closed_algebra
    (a b : Wₙ) (ha : a*a=0) (hb : b*b=0) (hab : b*a=-(a*b))
    {u v c : ℝ} (hc : c*(u*u+v*v)=1) :
    ((-2*c*c) • (u • a+v • b))*(u • b-v • a) +
       c • (a*b-b*a) = 0 := by
  simp only [smul_mul_assoc,mul_sub,add_mul,mul_smul_comm,ha,hb,smul_zero,zero_add,
    smul_add,smul_smul,hab,smul_neg,sub_neg_eq_add,add_zero]
  rw [← add_smul,← add_smul,← add_smul]
  have hh : u * (-2*c*c*u) + v * (-2*c*c*v) + (c+c) = 0 := by
    linear_combination (-2*c)*hc
  rw [hh,zero_smul]

theorem de_locally_one {p : Eₙ} {b : Smooth Eₙ}
    (h : b.val =ᶠ[nhds p] (fun _ => (1:ℝ))) : de p b = 0 := by
  unfold de
  rw [h.fderiv_eq]
  simp

theorem de_of_cutoff_identity (p : Eₙ) (u v c b : Smooth Eₙ)
    (hid : ∀ x, c.val x * (u.val x*u.val x+v.val x*v.val x) = b.val x)
    (hb : b.val =ᶠ[nhds p] (fun _ => (1:ℝ))) :
    de p c = (-2 * c.val p * c.val p) • (u.val p • de p u + v.val p • de p v) := by
  have hc' := (smooth_smooth Eₙ c).differentiable (by simp) p
  have hu' := (smooth_smooth Eₙ u).differentiable (by simp) p
  have hv' := (smooth_smooth Eₙ v).differentiable (by simp) p
  have hu2 : DifferentiableAt ℝ (fun x => u.val x*u.val x) p := hu'.fun_mul hu'
  have hv2 : DifferentiableAt ℝ (fun x => v.val x*v.val x) p := hv'.fun_mul hv'
  have hr' : DifferentiableAt ℝ (fun x => u.val x*u.val x+v.val x*v.val x) p := hu2.fun_add hv2
  have ham : (fun x => c.val x * (u.val x*u.val x+v.val x*v.val x)) = b.val := funext hid
  have hb' : fderiv ℝ b.val p = 0 := by rw [hb.fderiv_eq]; simp
  have hi : fderiv ℝ (fun x => c.val x * (u.val x*u.val x+v.val x*v.val x)) p = 0 := by
    rw [ham,hb']
  rw [fderiv_fun_mul hc' hr',fderiv_fun_add hu2 hv2,
    fderiv_fun_mul hu' hu',fderiv_fun_mul hv' hv'] at hi
  have hc : c.val p * (u.val p*u.val p+v.val p*v.val p) = 1 := (hid p).trans hb.self_of_nhds
  apply LinearMap.ext
  intro x
  have hj := DFunLike.congr_fun hi x
  simp only [add_apply,smul_apply,zero_apply,smul_eq_mul] at hj
  change fderiv ℝ c.val p x = (-2 * c.val p * c.val p) *
      (u.val p * fderiv ℝ u.val p x + v.val p * fderiv ℝ v.val p x)
  linear_combination c.val p * hj - fderiv ℝ c.val p x * hc

noncomputable def phaseCorrection (u v c b : Smooth Eₙ) (conn : Aₙ) : Aₙ :=
  Fsc c * (Fsc u * D (Fsc v)-Fsc v * D (Fsc u)) - Fsc b * conn

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
theorem phaseCorrection_cancels (p : Eₙ) (u v c b : Smooth Eₙ) (conn : Aₙ)
    (hid : ∀ x, c.val x * (u.val x*u.val x+v.val x*v.val x) = b.val x)
    (hb : b.val =ᶠ[nhds p] (fun _ => (1:ℝ))) :
    evalAt Eₙ Lₙ p (D conn + D (phaseCorrection u v c b conn)) = 0 := by
  unfold phaseCorrection
  simp only [map_add,map_sub,D_mul_Fsc,D_D,mul_zero,add_zero,map_mul,eval_Fsc,eval_D_Fsc]
  rw [de_locally_one hb,map_zero,zero_mul,zero_add,hb.self_of_nhds,map_one,one_mul]
  let a := ExteriorAlgebra.ι ℝ (de p u)
  let d := ExteriorAlgebra.ι ℝ (de p v)
  have hc : c.val p * (u.val p*u.val p+v.val p*v.val p) = 1 := (hid p).trans hb.self_of_nhds
  have hh := eval_phase_connection_closed_algebra a d (ExteriorAlgebra.ι_sq_zero _)
    (ExteriorAlgebra.ι_sq_zero _)
    (eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap (de p v) (de p u))) hc
  change _ = 0
  rw [de_of_cutoff_identity p u v c b hid hb,map_smul,map_add,map_smul,map_smul]
  simp only [← Algebra.smul_def] at *
  change evalAt Eₙ Lₙ p (D conn) +
    (((-2*c.val p*c.val p) • (u.val p • a+v.val p • d))*(u.val p • d-v.val p • a)
    +c.val p • (a*d-d*a)-evalAt Eₙ Lₙ p (D conn))=0
  rw [hh]
  abel

end
end PPT.Four.PhaseConnection


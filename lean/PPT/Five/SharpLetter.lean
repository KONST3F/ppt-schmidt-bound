
import PPT.Five.SharpSector
import PPT.Five.FirstTransfer
import PPT.Finite.PhaseTransfer

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Finite.Geometry
open PPT.Five

noncomputable section
set_option maxHeartbeats 1500000
variable {m : Nat}

theorem first_letter_sharp5
    (Y : Fin (m+1) → CMat 5) {B : CMat 5} (hT : Tail complexCoordinates Y B)
    (disk : DiskTest Y) (alg : EigenvalueExists ℂ)
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ) {H : ℝ}
    (hPar : ∀ M : ℝ, (∀ N : Nat, PPT.Finite.Five.combined N d ≤ M) → H*((5:Nat):ℝ)^2 ≤ M)
    (hSup : SharpUniform5 complexCoordinates (Y 0) B d)
    {i : Nat} {b : Rat} (hB : primitiveTable i = some b)
    {ρ U C : ℝ} (hρ : 0<ρ)
    (hmargin : 10*ρ+PPT.Inertia.defect complexCoordinates (Y 0) ≤
      1-(ev (frac i):ℝ)*ev (frac i))
    (hU : diskU5 ρ C≤U) (hUmax : U≤1/2)
    (hC : Roots.root (sqNorm (center (Y 0) B).re (center (Y 0) B).im)≤C) :
    H*(5*ρ)^2 ≤
      ((ev b:ℝ)*(PPT.Inertia.defect complexCoordinates (Y 0)+5*ρ)+5*U*ρ/4)^2 *
        (ρ+sqNorm (center (Y 0) B).re (center (Y 0) B).im/100) := by
  let c := (center (Y 0) B).re
  let e := (center (Y 0) B).im
  let a : ℝ := ev (frac i)
  let L : ℝ := ev (PPT.Five.primL (frac i))
  let δ := PPT.Inertia.defect complexCoordinates (Y 0)
  let off := C/10
  let U₀ := outerRadius ρ off
  have hL : L=1-a*a := by simp [L,a,PPT.Five.primL,ev_sub,ev_mul,ev1]
  have hM : 10*ρ+δ≤L := by rw [hL]; exact hmargin
  have hf0 : U₀ = diskU5 ρ C := by rfl
  have hU1 : U₀≤U := by rw [hf0]; exact hU
  have hUC : U₀≤1/2 := hU1.trans hUmax
  have hC0 : 0≤C := (Roots.nn _).trans hC
  have hoff : 0≤off := div_nonneg hC0 (by norm_num)
  have hc' : sqNorm c e≤C^2 := by
    have H := pow_le_pow_left₀ (Roots.nn _) hC 2
    rw [Roots.sq _ (sqNorm_nn _ _)] at H
    exact H
  have hcap : sqNorm (c/10) (e/10)≤off^2 := center_bound (by norm_num) hc'
  obtain ⟨hl,hu,hb⟩ := PPT.Five.primitive_table_data5 hB
  have ha0 : (0:ℝ)<a := by
    have H := ev_le (R:=ℝ) hl
    rw [ev_div,ev1,ev4] at H
    change 1/4≤a at H
    linarith
  have ha1 : a≤7/10 := by
    have H := ev_le (R:=ℝ) hu
    simpa only [a,ev_div,ev7,ev10] using H
  have hSharp := sharp_sector_of_table5 hB hUC
  have hen : ∀ r : ℂ, onChart r.re r.im c e 10 ρ →
      Phase.loss complexCoordinates (shifted (Y 0) B r) (1+complexCoordinates.re (PPT.Trace.sq r)) ≤ L ∧
      ∀ z, PPT.Singular.HasEigenvalue (shifted (Y 0) B r) z →
        Sector a U₀ (magnitude z.re) (z.im^2) (sqNorm r.re r.im) := by
    intro r hr
    have ht := (onChart_iff (show (0:ℝ)<10 by norm_num)).mp hr
    have hu := hT.loss_upper disk alg r
    conv at hu => rhs; rw [complexCoordinates.norm]
    change Phase.loss complexCoordinates (shifted (Y 0) B r) (1+complexCoordinates.re (PPT.Trace.sq r)) ≤
      δ+2*((5:Nat):ℝ)*sqNorm r.re r.im-2*direction r.re r.im c e at hu
    have hΛ : Phase.loss complexCoordinates (shifted (Y 0) B r) (1+complexCoordinates.re (PPT.Trace.sq r)) ≤ L := by
      norm_num at hu
      linarith
    refine ⟨hΛ,?_⟩
    intro z hz
    have hzL := single_defect complexCoordinates alg (A:=shifted (Y 0) B r)
      (τ:=1+complexCoordinates.re (PPT.Trace.sq r)) (hT.disk disk r) hz
    conv at hzL => lhs; rw [complexCoordinates.norm]
    have hzD := hT.disk disk r _ hz
    rw [complexCoordinates.norm,complexCoordinates.norm] at hzD
    have hR : PPT.Finite.Bound (sqNorm r.re r.im) U₀ := chart_radius hr hρ hoff hcap
    obtain ⟨hx0,_,_,hx2,_⟩ := magnitude_laws z.re
    have hy : 0≤z.im^2 := sq_nonneg _
    have hl' : 1+sqNorm r.re r.im-(magnitude z.re)^2+z.im^2≤L := by
      rw [hx2]
      refine le_trans ?_ hΛ
      simpa only [sqNorm,complexCoordinates] using hzL
    have haX : a≤magnitude z.re := by
      apply PPT.Finite.of_sq hx0
      rw [hL] at hl'
      linarith [hR.nn,hy]
    refine ⟨ha0,ha1,haX,hy,hR,?_⟩
    rw [← pow_two,hx2]
    simpa only [sqNorm,complexCoordinates] using hzD
  have hChart := estimate_of_sharp_uniform5 d hPar hSup hρ (by norm_num : (0:ℝ)<10) hSharp hen
  have hB0 : 0≤(ev b:ℝ) := ev_nonneg (by linarith [hb])
  have hδ0 : Disk complexCoordinates (Y 0) 1 := by
    have hZ := hT.disk disk (0:ℂ)
    change Disk complexCoordinates (shifted (Y 0) B (0:ℂ)) (1+complexCoordinates.re (PPT.Trace.sq (0:ℂ))) at hZ
    rw [shift_mathlib,zero_smul,add_zero,show PPT.Trace.sq (0:ℂ)=0 by simp [PPT.Trace.sq]] at hZ
    simpa [complexCoordinates] using hZ
  have hdef0 : 0≤δ := by
    have hh := (square_bounds complexCoordinates alg hδ0).2
    unfold δ PPT.Inertia.defect
    norm_num at hh ⊢
    linarith
  have hU0 : 0≤U₀ := sq_nonneg _
  have Ebase : 0≤(ev b:ℝ)*(δ+5*ρ)+5*U₀*ρ/4 := by positivity
  have EM : ((ev b:ℝ)*(δ+5*ρ)+5*U₀*ρ/4)^2 ≤ ((ev b:ℝ)*(δ+5*ρ)+5*U*ρ/4)^2 := by
    apply pow_le_pow_left₀ Ebase _ 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hU1) hρ.le]
  have hscale : sqNorm (c/10) (e/10) = sqNorm c e/100 := by unfold sqNorm; ring
  have hR0 : 0≤ρ+sqNorm (c/10) (e/10) := hρ.le.trans (le_add_of_nonneg_right (sqNorm_nn _ _))
  have HE := hChart.trans (mul_le_mul_of_nonneg_right EM hR0)
  change H*(5*ρ)^2 ≤ (ev b*(δ+5*ρ)+5*U*ρ/4)^2*(ρ+sqNorm c e/100)
  rw [←hscale]
  simpa only [Nat.cast_ofNat] using HE

#print axioms first_letter_sharp5
end
end PPT.Concrete


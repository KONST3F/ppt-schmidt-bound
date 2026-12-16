import PPT.Concrete.OrdinaryAdapter
import PPT.Five.Sharpen
import PPT.Five.Room
import PPT.Finite.DiskParity

/-! The strengthened dimension-five control region from an actual PPT pencil. -/
namespace PPT.Concrete

open Set Matrix
open PPT.Singular (eye HasEigenvalue)
open PPT.Trace (tr mul)
open PPT.Inertia (Readout Coordinates weight rows magnitude direction defect realTrace imTrace
  SignedData traceSq normalized_rows signed_disk_given unit_parts)
open PPT.Finite.Roots (root nn sq)
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

variable (P : NormalizedPencil 5)

def NormalizedPencil.β5 : ℝ := 1 - weight complexCoordinates.toReadout P.a 0

def NormalizedPencil.δ5 : ℝ := defect complexCoordinates (P.Y 0)

def NormalizedPencil.x5 : ℝ := realTrace complexCoordinates (P.Y 0)

def NormalizedPencil.r5 : ℝ := imTrace complexCoordinates (P.Y 0) (1/5)

def NormalizedPencil.X5 (i : Fin (P.m+1)) : PPT.Singular.Matrix 5 ℂ :=
  PPT.Inertia.smul (P.a i) (P.Y i)

def NormalizedPencil.traceC5 : ℂ :=
  PPT.total (List.finRange (P.m+1)) (fun i => PPT.Trace.sq (tr (PPT.Frame.fin 5) (P.X5 i)))

def NormalizedPencil.t5 : ℝ := P.traceC5.re

def NormalizedPencil.traceE5 : ℂ :=
  PPT.total (List.finRange (P.m+1)) (fun i =>
    PPT.total (List.finRange (P.m+1)) (fun j =>
      PPT.Trace.sq (tr (PPT.Frame.fin 5) (mul (PPT.Frame.fin 5) (P.X5 i) (P.X5 j)))))

private theorem nat5mul : ((5:Nat):ℝ)*(1/5) = 1 := by norm_num

theorem NormalizedPencil.t5_lower_norm :
    (1-P.β5)*((tr (PPT.Frame.fin 5) (P.Y 0)).re^2+
      (tr (PPT.Frame.fin 5) (P.Y 0)).im^2) ≤ P.t5 := by
  let L := complexCoordinates.toReadout
  let s := List.finRange (P.m+1)
  have he := PPT.Analytic.each_le_total s
    (f:=fun i => L.re (PPT.Trace.sq (tr (PPT.Frame.fin 5) (P.X5 i))))
    (fun i _ => L.pos _ (PPT.Hermitian.cone_norm _)) (List.mem_finRange (0:Fin (P.m+1)))
  have ht : PPT.Analytic.total s (fun i => L.re (PPT.Trace.sq (tr (PPT.Frame.fin 5) (P.X5 i)))) = P.t5 :=
    (L.total_real _ _).symm
  have htr : tr (PPT.Frame.fin 5) (P.X5 0) = P.a 0*tr (PPT.Frame.fin 5) (P.Y 0) :=
    PPT.Inertia.tr_smul _ _ _
  rw [ht,htr,L.sq_product] at he
  change L.re (PPT.Trace.sq (P.a 0)) * complexCoordinates.re (PPT.Trace.sq (tr
    (PPT.Frame.fin 5) (P.Y 0))) ≤ P.t5 at he
  rw [complexCoordinates.norm (tr (PPT.Frame.fin 5) (P.Y 0))] at he
  unfold NormalizedPencil.β5 weight
  rw [sub_sub_cancel]
  exact he

theorem NormalizedPencil.traceBonus5 :
    (2/3:ℝ)*25+(4/3)*P.t5+P.t5^2/15 ≤ P.traceE5.re := by
  let F := PPT.Frame.fin (P.m+1)
  have h := PPT.Inertia.ppt_pencil_trace_bonus (show 0<5 by decide) F P.X5 P.ppt
  have hn : 5 + (PPT.Inertia.pairs 5).length = 15 := by decide
  dsimp only at h
  change PPT.Inertia.Squares (P.traceE5 - (((((5:Nat):ℂ)*((5:Nat):ℂ)+P.traceC5)^2/
    ((5+(PPT.Inertia.pairs 5).length:Nat):ℂ))-((5:Nat):ℂ)*((5:Nat):ℂ)-2*P.traceC5)) at h
  rw [hn,show ((5:Nat):ℂ)*((5:Nat):ℂ) = 25 by norm_num] at h
  have hpos := complexCoordinates.toReadout.pos _ h.cone
  have hs : PPT.Inertia.Squares P.traceC5 := PPT.Inertia.Squares.sum _ _ (fun _ => PPT.Inertia.Squares.norm _)
  have hbar := hs.real
  rw [bar_complex,Complex.star_def] at hbar
  have him := congrArg Complex.im hbar
  rw [Complex.conj_im] at him
  have he : P.traceC5 = (P.t5:ℂ) := Complex.ext (by simp [NormalizedPencil.t5]) (by simp; linarith)
  have hsub :
      (((25+P.traceC5)^2/(15:ℂ))-25-2*P.traceC5) =
      ((((25+P.t5)^2/(15:ℝ))-25-2*P.t5):ℝ) := by
    rw [he]
    push_cast
    rfl
  change 0 ≤ (P.traceE5 - (((25+P.traceC5)^2/(15:ℂ))-25-2*P.traceC5)).re at hpos
  rw [hsub,Complex.sub_re,Complex.ofReal_re] at hpos
  nlinarith

theorem NormalizedPencil.domain5 :
    0 ≤ P.β5 ∧ P.β5 ≤ 1/4 ∧ 0 ≤ P.δ5 ∧ P.δ5 ≤ 14/15 ∧
    (4/3:ℝ)*P.t5+P.t5^2/15 ≤ 25*PPT.Five.surplus5 P.β5 P.δ5 := by
  let L := complexCoordinates.toReadout
  let β := P.β5
  let δ := P.δ5
  let ξ : ℝ := 1/5
  let F := List.finRange (P.m+1)
  let J := (List.finRange P.m).map Fin.succ
  let W := weight L P.a
  let G := rows L ξ P.Y
  have hξ : 0 < ξ := by norm_num [ξ]
  have h₀ : W 0 = 1-β := by simp [W,β,NormalizedPencil.β5,L]
  have hβ : PPT.Analytic.total J W = β := by
    have hg := P.weight_one
    rw [List.finRange_succ,PPT.Analytic.total_cons] at hg
    unfold β NormalizedPencil.β5 W L J
    linarith
  let μ : ℝ := root (ξ^2 * L.re (PPT.Trace.sq (tr (PPT.Frame.fin 5) (P.Y 0))))
  have hμ : μ^2 = ξ^2*L.re (PPT.Trace.sq (tr (PPT.Frame.fin 5) (P.Y 0))) :=
    PPT.Finite.Roots.sq _ (mul_nonneg (sq_nonneg ξ) (L.pos _ (PPT.Hermitian.cone_norm _)))
  have hlead : G 0 0 = (1-δ/5)^2 := by
    have h := PPT.Inertia.leading_entry complexCoordinates (P.Y 0) P.phase nat5mul
    change G 0 0 = _
    change G 0 0 = (1-(1/5:ℝ)+(1-δ)*(1/5))^2 at h
    convert h using 1
    ring
  have hP : PPT.Finite.WeightedPencil ξ (2/3:ℝ) β (1-δ) μ := by
    have h := PPT.Inertia.leading_estimates L complex_eigenvalue_exists P.a P.Y P.ppt P.disk
      (x:=ξ) (c:=2/3) (β:=β) (α:=1-δ) (μ:=μ)
      nat5mul hξ (by norm_num) (by norm_num) hμ P.maxWeight h₀ hβ
      (PPT.Inertia.leading_entry complexCoordinates (P.Y 0) P.phase nat5mul)
    exact h
  obtain ⟨hb0,hmax,hmass,_⟩ := PPT.Finite.finite_pencil_bounds (by norm_num) hP
  have hb1 := PPT.Five.beta_bound hb0 hmax hmass
  have hG := normalized_rows L complex_eigenvalue_exists P.Y P.disk nat5mul hξ
  have hw (j : Fin (P.m+1)) (_hj : j ∈ 0::J) : 0 ≤ W j :=
    L.pos _ (PPT.Hermitian.cone_norm _)
  change PPT.Analytic.RowData F G at hG
  have heF : F = 0::J := List.finRange_succ
  rw [heF] at hG
  have hup := PPT.Five.sharpen_rows 0 J W G hG hw (show 0 ≤ 2*W 0-PPT.Analytic.total J W by
    rw [h₀,hβ]; linarith)
  rw [h₀,hβ,hlead,← heF] at hup
  have escale : PPT.Analytic.energy F W G = ξ^2 * P.traceE5.re := by
    calc
      _ = ξ^2 * PPT.Analytic.total F (fun i => PPT.Analytic.total F (fun j =>
        L.re (PPT.Trace.sq (PPT.Inertia.traceRow P.X5 i j)))) :=
          PPT.Inertia.scaled_energy L ξ P.a P.Y
      _ = _ := by
        congr 1
        unfold NormalizedPencil.traceE5
        change _ = L.re _
        rw [L.total_real]
        congr 1
        funext j
        rw [L.total_real]
        rfl
  rw [escale] at hup
  have hup' : P.traceE5.re ≤ 25*(PPT.Five.surplus5 β δ+2/3) := by
    rw [PPT.Five.surplus5_expand]
    unfold ξ at hup
    linarith [show (1-β)^2*(1-δ/5)^2+β^2+(2*(1-β)-β)*β*(1-(1-δ/5)^2) =
      (1-2*β)^2*(1-δ/5)^2+2*β*(1-β) by ring]
  have htrace : (4/3:ℝ)*P.t5+P.t5^2/15 ≤ 25*PPT.Five.surplus5 β δ :=
    by linarith [P.traceBonus5]
  have hS : PPT.Inertia.Squares P.traceC5 := PPT.Inertia.Squares.sum _ _ (fun _ => PPT.Inertia.Squares.norm _)
  have ht : 0 ≤ P.t5 := complexCoordinates.pos _ hS.cone
  have hf : 0 ≤ PPT.Five.surplus5 β δ := by nlinarith [sq_nonneg P.t5]
  have hδ_le : δ ≤ 5 := by
    unfold δ NormalizedPencil.δ5 defect
    have hh := P.real
    change 0 ≤ complexCoordinates.re (PPT.Inertia.traceSq (P.Y 0)) at hh
    norm_num
    linarith
  have hδup := PPT.Five.delta_bound hb0 hb1 hδ_le hf
  have htr := PPT.Inertia.diagonal_data (P.Y 0) P.V P.W P.z
    (by rw [mul_fin,eye_fin]; exact P.invertibleW) (P.conjugate.trans (similar_std _ _ _).symm)
  obtain ⟨_,_,_,hdisk,_⟩ := signed_disk_given complexCoordinates P.Y P.disk 0 nat5mul P.z htr.1 htr.2.1 htr.2.2
  have hδ0 : 0 ≤ δ := by
    have hh := (PPT.Analytic.disk_bounds (by norm_num) hdisk).1
    change 1-δ ≤ 1 at hh
    linarith
  exact ⟨hb0,hb1,hδ0,hδup,htrace⟩

theorem NormalizedPencil.spectralFive :
    ∃ v : Nat, v ≤ 5 ∧ v%2 = 1 ∧
      PPT.Analytic.DiskData (1/5:ℝ) (1-P.δ5) P.r5 (List.finRange 5)
        (fun i => magnitude (P.z i).re) (fun i => (P.z i).im) ∧
      SignedData v P.x5 (List.finRange 5) (fun i => direction (P.z i).re)
        (fun i => magnitude (P.z i).re) := by
  have hh := PPT.Inertia.diagonal_data (P.Y 0) P.V P.W P.z
    (by rw [mul_fin,eye_fin]; exact P.invertibleW) (P.conjugate.trans (similar_std _ _ _).symm)
  exact signed_disk_given complexCoordinates P.Y P.disk 0 nat5mul P.z hh.1 hh.2.1 hh.2.2

structure FiveParameters (P : NormalizedPencil 5) where
  v : Nat
  vl : v ≤ 5
  vp : v%2 = 1
  controls : PPT.Five.Controls ℝ v
  beta_eq : controls.β = P.β5
  delta_eq : controls.δ = P.δ5
  real_eq : controls.x = P.x5
  trace_eq : controls.t = P.t5
  disk : PPT.Analytic.DiskData (1/5:ℝ) (1-P.δ5) P.r5 (List.finRange 5)
    (fun i => magnitude (P.z i).re) (fun i => (P.z i).im)
  signed : SignedData v P.x5 (List.finRange 5) (fun i => direction (P.z i).re)
    (fun i => magnitude (P.z i).re)

theorem NormalizedPencil.hasFiveParameters : Nonempty (FiveParameters P) := by
  obtain ⟨v,hv,hpar,hL,hε⟩ := P.spectralFive
  obtain ⟨hb0,hb1,hd0,hd1,ht⟩ := P.domain5
  have h0 : 0 ≤ P.x5 := (PPT.Inertia.magnitude_laws _).1
  have hn : v ≠ 0 := by omega
  have hsign := PPT.Finite.signs_of_list nat5mul (by norm_num) h0 (by linarith) hL
    (show PPT.Finite.SignData v P.x5 (List.finRange 5) (fun i => direction (P.z i).re)
      (fun i => magnitude (P.z i).re) from hε)
  rw [ite_eq_right hn] at hsign
  have htr := P.t5_lower_norm
  have hrX : P.x5^2 = (tr (PPT.Frame.fin 5) (P.Y 0)).re^2 :=
    (PPT.Inertia.magnitude_laws _).2.2.2.1
  have hLower : (1-P.β5)*P.x5^2 ≤ P.t5 := by
    rw [hrX]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)).trans htr
  let s : PPT.Five.Controls ℝ v := ⟨P.β5,P.δ5,P.x5,P.t5,by omega,⟨hb0,hb1⟩,⟨hd0,hd1⟩,
    ⟨h0,hsign.1⟩,hsign.2,hLower,ht⟩
  exact ⟨⟨v,hv,hpar,s,rfl,rfl,rfl,rfl,hL,hε⟩⟩

noncomputable def NormalizedPencil.fiveParameters : FiveParameters P :=
  Classical.choice P.hasFiveParameters

namespace FiveParameters
variable {P : NormalizedPencil 5} (S : FiveParameters P)

theorem eig_parts (i : Fin 5) :
    (1-S.controls.δ) ≤ (P.z i).re^2 ∧ (P.z i).re^2+(P.z i).im^2 ≤ 1 := by
  have hi := List.mem_finRange i
  have h₁ := (PPT.Analytic.disk_bounds (by norm_num) S.disk).2.2 i hi
  have h₂ := S.disk.2.1 i hi
  rw [(PPT.Inertia.magnitude_laws _).2.2.2.1] at h₁ h₂
  rw [S.delta_eq]
  exact ⟨h₁,h₂⟩

include S in
theorem re_ne_zero (i : Fin 5) : (P.z i).re ≠ 0 := by
  have h := (S.eig_parts i).1
  have hd := S.controls.delta.2
  intro hi
  rw [hi] at h
  norm_num at h
  linarith

theorem radius_trace :
    (5*P.r5)^2 ≤ PPT.Five.traceResid S.controls := by
  have htr := P.t5_lower_norm
  have hrX : P.x5^2 = (tr (PPT.Frame.fin 5) (P.Y 0)).re^2 :=
    (PPT.Inertia.magnitude_laws _).2.2.2.1
  have hrY : (5*P.r5)^2 = (tr (PPT.Frame.fin 5) (P.Y 0)).im^2 := by
    let b := (tr (PPT.Frame.fin 5) (P.Y 0)).im
    change (5*((1/5:ℝ)*magnitude b))^2 = b^2
    rw [show (5*((1/5:ℝ)*magnitude b)) = magnitude b by ring]
    exact (PPT.Inertia.magnitude_laws b).2.2.2.1
  unfold PPT.Five.traceResid PPT.Five.m2
  have hb : 0 < 1-S.controls.β := by linarith [S.controls.beta.2]
  apply le_sub_iff_add_le.mpr
  rw [le_div_iff₀ hb, S.real_eq, S.beta_eq, S.trace_eq, ← pow_two P.x5, hrX, hrY]
  convert htr using 1
  ring

theorem radius_spectral : P.r5^2 ≤ S.controls.δ/10 := by
  have h := (PPT.Analytic.disk_bounds (by norm_num) S.disk).2.1
  change 2*P.r5^2 ≤ (1-(1-P.δ5))*(1/5) at h
  rw [S.delta_eq]
  linarith

theorem radius_odd : P.r5^2 ≤ PPT.Five.oddResid S.controls/5 := by
  let L := List.finRange 5
  let a := fun i : Fin 5 => (P.z i).re
  let b := fun i : Fin 5 => (P.z i).im
  have hx : (PPT.Analytic.total L a)^2 = P.x5^2 := by
    have hs := S.signed.2.2
    simp only [(PPT.Inertia.magnitude_laws _).2.2.1] at hs
    rcases hs with he|he
    · change PPT.Analytic.total L a = P.x5 at he; rw [he]
    · change PPT.Analytic.total L a = -P.x5 at he; rw [he,neg_sq]
  have ho := PPT.Finite.Geometry.odd_defect (x:=a) (y:=fun _ => (0:ℝ)) (L:=L) (τ:=1)
    (by norm_num) (by decide) (fun i _ => by
      have hh := (S.eig_parts i).2
      have h := sq_nonneg (b i)
      change a i^2+b i^2 ≤ 1 at hh
      linarith)
  simp only [zero_pow (by decide : (2:Nat) ≠ 0),add_zero,hx] at ho
  have hD := S.disk.2.2.1
  have hd : PPT.Analytic.total L (fun i => 1-a i^2)+PPT.Analytic.total L (fun i => b i^2) = P.δ5 := by
    rw [← PPT.Analytic.total_add]
    simp only [(PPT.Inertia.magnitude_laws _).2.2.2.1] at hD
    change PPT.Analytic.total L (fun i => 1-a i^2+b i^2) = 1-(1-P.δ5) at hD
    simpa only [sub_sub_cancel] using hD
  have he := PPT.Analytic.sum_squared L b
  have hr := S.disk.2.2.2
  change P.r5^2 = (PPT.Analytic.total L b)^2*(1/5:ℝ)^2 at hr
  have he5 : (L.length:ℝ) = 5 := rfl
  rw [he5] at he
  unfold PPT.Five.oddResid
  rw [S.real_eq,S.delta_eq]
  nlinarith
end FiveParameters

end
end PPT.Concrete



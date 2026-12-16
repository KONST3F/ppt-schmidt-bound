import PPT.Low.QubitRegularized
import PPT.Concrete.Atoms

/-! Passing from regularized two-qubit systems to every PSD/PPT state.
The normalized slice is compact via the independently constructed
convex hull of unit rank-one projectors. -/
namespace PPT.Low
open Matrix Set Filter
open scoped Topology BigOperators Kronecker ComplexOrder ComplexConjugate

noncomputable section

abbrev FinPair := Fin 2 × Fin 2
abbrev FinPairMat := Matrix FinPair FinPair ℂ

def rb (i : Bool) : Fin 2 := if i then 1 else 0
def rf (i : Fin 2) : Bool := i.val == 1

theorem rb_rf (i : Fin 2) : rb (rf i)=i := by unfold rb rf; decide +revert

def reindexBoth {A B C D : Type} (P : C → A) (Q : D → B) (ρ : PPT.State A B ℂ) : PPT.State C D ℂ :=
  PPT.swap (PPT.restrictLeft (PPT.swap (PPT.restrictLeft ρ P)) Q)

theorem reindexBoth_apply {A B C D : Type} (P : C → A) (Q : D → B) (ρ : PPT.State A B ℂ)
    (i j : C × D) : reindexBoth P Q ρ i j = ρ (P i.1,Q i.2) (P j.1,Q j.2) := rfl

theorem reindexBoth_ppt {A B C D : Type} (P : C → A) (Q : D → B) {ρ : PPT.State A B ℂ}
    (h : PPT.IsPPT ρ) : PPT.IsPPT (reindexBoth P Q ρ) :=
  PPT.swap_ppt (PPT.restrict_ppt (PPT.swap_ppt (PPT.restrict_ppt h P)) Q)

theorem reindexBoth_schmidt {A B C D : Type} (P : C → A) (Q : D → B) {ρ : PPT.State A B ℂ}
    {n : Nat} (h : PPT.SchmidtLE n ρ) : PPT.SchmidtLE n (reindexBoth P Q ρ) :=
  PPT.swap_schmidt (PPT.restrict_schmidt Q (PPT.swap_schmidt (PPT.restrict_schmidt P h)))

theorem finTwo_regularized (ρ : FinPairMat) (hρ : PPT.IsPPT ρ) {ε : ℝ} (he : 0<ε) :
    PPT.SchmidtLE 1 (ρ+(ε:ℂ) • (1:FinPairMat)) := by
  let β : PairMat := reindexBoth rb rb ρ
  have hβ : PPT.IsPPT β := reindexBoth_ppt rb rb hρ
  have H := reindexBoth_schmidt rf rf (qubit_regularized_schmidt β hβ ε he)
  have heq : reindexBoth rf rf (β+(ε:ℂ) • (1:PairMat)) = ρ+(ε:ℂ) • (1:FinPairMat) := by
    funext i j
    have E (i j : Fin 2) : rf i=rf j ↔ i=j :=
      ⟨fun h => by simpa only [rb_rf] using congrArg rb h,congrArg rf⟩
    change (β+(ε:ℂ) • (1:PairMat)) (rf i.1,rf i.2) (rf j.1,rf j.2) = _
    have HB : β (rf i.1,rf i.2) (rf j.1,rf j.2)=ρ i j := by
      change ρ (rb (rf i.1),rb (rf i.2)) (rb (rf j.1),rb (rf j.2)) = _
      rw [rb_rf,rb_rf,rb_rf,rb_rf]
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    simp only [Matrix.add_apply, Matrix.smul_apply,HB, Matrix.one_apply,Prod.mk.injEq,E]
  rwa [heq] at H

theorem schmidt_real_scale {A B : Type} {r : Nat} {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : PPT.SchmidtLE r ρ) {a : ℝ} (ha : 0≤a) : PPT.SchmidtLE r (a • ρ) := by
  obtain ⟨I,F,X,hX,hR⟩ := hρ
  let c : ℂ := Real.sqrt a
  refine ⟨I,F,fun i t => c*X i t,?_,fun t => PPT.Rational.rank_scale c (hR t)⟩
  intro i j
  change PPT.ip F.items (fun t => c*X i t) (fun t => c*X j t) = _
  have El (x y : I → ℂ) : PPT.ip F.items (fun t => c*x t) y = c*PPT.ip F.items x y := by
    simpa only [zero_mul,add_zero] using PPT.ip_mix F.items x x y c 0
  have Er (x y : I → ℂ) : PPT.ip F.items x (fun t => c*y t) = star c*PPT.ip F.items x y := by
    simpa only [zero_mul,add_zero,PPT.Concrete.bar_complex,star_zero] using PPT.ip_mix_right F.items y y x c 0
  rw [El,Er,hX,←mul_assoc]
  change c*star c*ρ i j=(a:ℂ)*ρ i j
  have eq : c*star c = (a:ℂ) := by
    unfold c
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul, ← pow_two,Real.sq_sqrt ha]
  rw [eq]

def shifted (ρ : FinPairMat) (ε : ℝ) : FinPairMat := ρ + ε • (1 : FinPairMat)
def shiftTrace (ρ : FinPairMat) (ε : ℝ) : ℝ := (shifted ρ ε).trace.re

def normalizeShift (ρ : FinPairMat) (ε : ℝ) : FinPairMat := (shiftTrace ρ ε)⁻¹ • shifted ρ ε

theorem shift_trace_eq (ρ : FinPairMat) (ε : ℝ) : shiftTrace ρ ε = ρ.trace.re+4*ε := by
  unfold shiftTrace shifted
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Complex.add_re]
  change _ + ((ε:ℂ)*(Fintype.card FinPair : ℂ)).re = _
  norm_num [Complex.mul_re,Fintype.card_prod]
  ring

theorem normalize_shift_trace_one (ρ : FinPairMat) {ε : ℝ} (h : shiftTrace ρ ε ≠ 0) :
    (normalizeShift ρ ε).trace.re=1 := by
  unfold normalizeShift
  rw [Matrix.trace_smul]
  change ((((shiftTrace ρ ε)⁻¹ : ℝ):ℂ) * (shifted ρ ε).trace).re = 1
  rw [Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
  change (shiftTrace ρ ε)⁻¹ * shiftTrace ρ ε=1
  exact inv_mul_cancel₀ h

theorem normalized_limit (ρ : FinPairMat) (hρ : 0<ρ.trace.re) :
    Tendsto (normalizeShift ρ) (𝓝[>] (0:ℝ)) (𝓝 ((ρ.trace.re)⁻¹ • ρ)) := by
  have hc : Continuous (shifted ρ) := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Continuous (shiftTrace ρ) := Complex.continuous_re.comp hc.matrix_trace
  have e₀ : shifted ρ 0=ρ := by simp [shifted]
  have tr₀ : shiftTrace ρ 0=ρ.trace.re := by simp [shiftTrace,e₀]
  have hi : ContinuousAt (fun t => (shiftTrace ρ t)⁻¹) (0:ℝ) :=
    ht.continuousAt.inv₀ (by rw [tr₀]; exact hρ.ne')
  have hh : ContinuousAt (normalizeShift ρ) 0 := hi.smul hc.continuousAt
  simpa only [normalizeShift,e₀,tr₀] using hh.tendsto.mono_left nhdsWithin_le_nhds

theorem finTwo_ppt_schmidt (ρ : FinPairMat) (hρ : PPT.IsPPT ρ) : PPT.SchmidtLE 1 ρ := by
  have hp := ((PPT.Concrete.ppt_iff_posSemidef ρ).mp hρ).1
  have tre := Complex.nonneg_iff.mp hp.trace_nonneg
  by_cases h0 : ρ.trace.re=0
  · have trZ : ρ.trace=0 := Complex.ext h0 tre.2.symm
    have hz : ρ=0 := hp.trace_eq_zero_iff.mp trZ
    rw [hz]
    exact ⟨Fin 0,PPT.Frame.fin 0,fun _ x => Fin.elim0 x,fun _ _ => rfl,fun x => Fin.elim0 x⟩
  have hpos : 0<ρ.trace.re := lt_of_le_of_ne tre.1 (Ne.symm h0)
  have hnormalize : ∀ t : ℝ, 0<t → normalizeShift ρ t ∈ convexHull ℝ (PPT.Concrete.singularProjectors 2) := by
    intro t ht
    have trpos : 0<shiftTrace ρ t := by rw [shift_trace_eq]; linarith
    apply (PPT.Concrete.schmidt_traceOne_hull (n:=1) _ (normalize_shift_trace_one ρ trpos.ne')).mp
    apply schmidt_real_scale _ (inv_nonneg.mpr trpos.le)
    exact finTwo_regularized ρ hρ ht
  have hL : (ρ.trace.re)⁻¹ • ρ ∈ convexHull ℝ (PPT.Concrete.singularProjectors 2) :=
    (PPT.Concrete.singularHull_compact 2).isClosed.mem_of_tendsto (normalized_limit ρ hpos)
      (Filter.mem_of_superset self_mem_nhdsWithin (fun t ht => hnormalize t ht))
  have hN := (PPT.Concrete.schmidt_traceOne_hull (n:=1) _ (by
    simpa only [normalizeShift,shifted,show shiftTrace ρ 0=ρ.trace.re by simp [shift_trace_eq],
      zero_smul,add_zero] using normalize_shift_trace_one ρ (ε:=0) (by simp [shift_trace_eq,h0]))).mpr hL
  have hS := schmidt_real_scale hN hpos.le
  rwa [smul_smul,mul_inv_cancel₀ h0,one_smul] at hS

/-- The full two-by-two case, including singular input density operators. -/
theorem ppt_two_by_two (ρ : FinPairMat) (hρ : ρ.PosSemidef)
    (hΓ : (PPT.Concrete.partialTranspose ρ).PosSemidef) : PPT.Concrete.SchmidtNumberLE 1 ρ :=
  finTwo_ppt_schmidt ρ ((PPT.Concrete.ppt_iff_posSemidef _).mpr ⟨hρ,hΓ⟩)

end
end PPT.Low

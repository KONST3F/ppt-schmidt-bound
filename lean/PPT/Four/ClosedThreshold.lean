import PPT.RankSplit.RightNormalize
import PPT.Low.QubitClosed

/-! Passing a square-system maximal Schmidt bound from positive-definite
inputs to all PPT matrices, in every finite dimension. -/
namespace PPT.Four
open Matrix Set Filter
open scoped Topology BigOperators ComplexOrder ComplexConjugate

noncomputable section

abbrev MatD (d : Nat) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

def shiftedD {d : Nat} (ρ : MatD d) (ε : ℝ) : MatD d := ρ + ε • (1 : MatD d)
def traceD {d : Nat} (ρ : MatD d) (ε : ℝ) : ℝ := (shiftedD ρ ε).trace.re

def normalizedD {d : Nat} (ρ : MatD d) (ε : ℝ) : MatD d := (traceD ρ ε)⁻¹ • shiftedD ρ ε

theorem pt_one {d : Nat} : PPT.RankSplit.pt (1:MatD d)=1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [PPT.Concrete.partialTranspose,Matrix.one_apply,Prod.mk.injEq]
  by_cases ij : i=j
  · subst j
    rfl
  · simp [ij,Ne.symm ij]

theorem shiftD_is_strict {d : Nat} {ρ : MatD d} (h : PPT.RankSplit.IsPhysicalPPT ρ)
    {t : ℝ} (ht : 0<t) : (shiftedD ρ t).PosDef ∧ (PPT.RankSplit.pt (shiftedD ρ t)).PosSemidef := by
  have Hp : (t • (1:MatD d)).PosDef := Matrix.PosDef.one.smul ht
  refine ⟨Matrix.PosDef.posSemidef_add h.1 Hp,?_⟩
  have P : PPT.RankSplit.pt (shiftedD ρ t) = PPT.RankSplit.pt ρ + t • PPT.RankSplit.pt (1:MatD d) := rfl
  rw [P,pt_one]
  exact h.2.add Hp.posSemidef

theorem trace_shiftD {d : Nat} (ρ : MatD d) (t : ℝ) : traceD ρ t=ρ.trace.re+t*(d:ℝ)^2 := by
  unfold traceD shiftedD
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Complex.add_re]
  change _+((t:ℂ)*(Fintype.card (Fin d × Fin d):ℂ)).re = _
  simp [Complex.mul_re,Fintype.card_prod,pow_two]

theorem trace_normalizedD {d : Nat} (ρ : MatD d) {t : ℝ} (h : traceD ρ t≠0) :
    (normalizedD ρ t).trace.re=1 := by
  unfold normalizedD
  rw [Matrix.trace_smul]
  change ((((traceD ρ t)⁻¹ : ℝ):ℂ)*(shiftedD ρ t).trace).re=1
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact inv_mul_cancel₀ h

theorem normalized_limitD {d : Nat} (ρ : MatD d) (hρ : 0<ρ.trace.re) :
    Tendsto (normalizedD ρ) (𝓝[>] (0:ℝ)) (𝓝 ((ρ.trace.re)⁻¹ • ρ)) := by
  have hc : Continuous (shiftedD ρ) := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Continuous (traceD ρ) := Complex.continuous_re.comp hc.matrix_trace
  have e₀ : shiftedD ρ 0=ρ := by simp [shiftedD]
  have tr₀ : traceD ρ 0=ρ.trace.re := by simp [traceD,e₀]
  have hi : ContinuousAt (fun t => (traceD ρ t)⁻¹) (0:ℝ) :=
    ht.continuousAt.inv₀ (by rw [tr₀]; exact hρ.ne')
  have hh : ContinuousAt (normalizedD ρ) 0 := hi.smul hc.continuousAt
  simpa only [normalizedD,e₀,tr₀] using hh.tendsto.mono_left nhdsWithin_le_nhds

theorem square_schmidt_threshold_from_strict {n : Nat}
    (strict : ∀ ρ : MatD (n+1), ρ.PosDef → (PPT.RankSplit.pt ρ).PosSemidef → PPT.SchmidtLE n ρ)
    (ρ : MatD (n+1)) (hρ : PPT.RankSplit.IsPhysicalPPT ρ) : PPT.SchmidtLE n ρ := by
  have tre := Complex.nonneg_iff.mp hρ.1.trace_nonneg
  by_cases h0 : ρ.trace.re=0
  · have trZ : ρ.trace=0 := Complex.ext h0 tre.2.symm
    have hz : ρ=0 := hρ.1.trace_eq_zero_iff.mp trZ
    rw [hz]
    exact ⟨Fin 0,PPT.Frame.fin 0,fun _ x => Fin.elim0 x,fun _ _ => rfl,fun x => Fin.elim0 x⟩
  have hpos : 0<ρ.trace.re := lt_of_le_of_ne tre.1 (Ne.symm h0)
  have hnormalize : ∀ t : ℝ, 0<t → normalizedD ρ t ∈ convexHull ℝ (PPT.Concrete.singularProjectors (n+1)) := by
    intro t ht
    have trpos : 0<traceD ρ t := by rw [trace_shiftD]; positivity
    apply (PPT.Concrete.schmidt_traceOne_hull (n:=n) _ (trace_normalizedD ρ trpos.ne')).mp
    apply PPT.Low.schmidt_real_scale _ (inv_nonneg.mpr trpos.le)
    exact strict _ (shiftD_is_strict hρ ht).1 (shiftD_is_strict hρ ht).2
  have hL : (ρ.trace.re)⁻¹ • ρ ∈ convexHull ℝ (PPT.Concrete.singularProjectors (n+1)) :=
    (PPT.Concrete.singularHull_compact (n+1)).isClosed.mem_of_tendsto (normalized_limitD ρ hpos)
      (Filter.mem_of_superset self_mem_nhdsWithin (fun t ht => hnormalize t ht))
  have hN := (PPT.Concrete.schmidt_traceOne_hull (n:=n) _ (by
    simpa only [normalizedD,shiftedD,show traceD ρ 0=ρ.trace.re by simp [trace_shiftD],
      zero_smul,add_zero] using trace_normalizedD ρ (t:=0) (by simp [trace_shiftD,h0]))).mpr hL
  have hS := PPT.Low.schmidt_real_scale hN hpos.le
  rwa [smul_smul,mul_inv_cancel₀ h0,one_smul] at hS

end
end PPT.Four

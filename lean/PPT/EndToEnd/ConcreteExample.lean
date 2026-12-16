import PPT.ExampleBridge
import PPT.EndToEnd.FourProductContract

/-! Standard complex notions for the explicit rank-seven example. -/
namespace PPT.EndToEnd.ConcreteExample

open scoped ComplexOrder ComplexConjugate BigOperators
open PPT.Example
open Matrix
noncomputable section

abbrev ExampleMatrix := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

/-- Rational manuscript entries, embedded in the ordinary complex field. -/
def state : ExampleMatrix := rho (K:=ℂ)

private theorem total_fin {n : Nat} (f : Fin n → ℂ) :
    PPT.total (PPT.Frame.fin n).items f = ∑ i, f i :=
  (PPT.Singular.sigma_total f).symm.trans (PPT.Concrete.sigma_sum f)

private theorem total_quad (f : Quad → ℂ) : PPT.total F44.items f = ∑ i, f i := by
  unfold F44 F4
  rw [PPT.Trace.total_prod,total_fin,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => total_fin (fun j => f (i,j)))

theorem trace_one : state.trace = 1 := by
  have H := PPT.Example.normalized (K:=ℂ)
  change PPT.total F44.items (fun i => state i i) = 1 at H
  rw [total_quad] at H
  exact H

theorem standard_ppt : state.PosSemidef ∧
    (PPT.Concrete.partialTranspose state).PosSemidef :=
  (PPT.Concrete.ppt_iff_posSemidef state).mp (PPT.Example.rho_ppt (K:=ℂ))

theorem standard_partial_transpose_pd :
    (PPT.Concrete.partialTranspose state).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨standard_ppt.2.isHermitian, ?_⟩
  intro x hx
  have hx' : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨hc,hn⟩ := PPT.Example.gamma_strict x hx'
  rw [total_quad] at hc hn
  change _ ∧ _ at hc
  change 0 < ∑ i, star (x i) *
    (∑ j, PPT.Concrete.partialTranspose state i j * x j)
  have he : (∑ i, PPT.bar (x i) * PPT.Rational.action F44 (PPT.gamma (rho (K:=ℂ))) x i) =
      ∑ i, star (x i) * (∑ j, PPT.Concrete.partialTranspose state i j * x j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [PPT.Concrete.bar_complex]
    congr 1
  rw [← he]
  exact lt_of_le_of_ne' ((Complex.nonneg_iff).mpr ⟨hc.2,hc.1.symm⟩) hn

theorem standard_rank : Matrix.rank state = 7 := by
  obtain ⟨U,V,L,R,hM,hL,hR⟩ := PPT.Example.rho_rank_seven (K:=ℂ)
  let Um : Matrix Quad (Fin 7) ℂ := Matrix.of U
  let Vm : Matrix (Fin 7) Quad ℂ := Matrix.of V
  let Lm : Matrix (Fin 7) Quad ℂ := Matrix.of L
  let Rm : Matrix Quad (Fin 7) ℂ := Matrix.of R
  have hm : state = Um * Vm := by
    refine Matrix.ext (fun i j => ?_)
    change state i j = ∑ k : Fin 7, U i k * V k j
    rw [←total_fin]
    exact congrFun (congrFun hM i) j
  have hl : Lm * Um = (1 : Matrix (Fin 7) (Fin 7) ℂ) := by
    refine Matrix.ext (fun i j => ?_)
    rw [Matrix.one_apply]
    change (∑ k : Quad, L i k * U k j) = if i=j then 1 else 0
    rw [←total_quad]
    exact congrFun (congrFun hL i) j
  have hr : Vm * Rm = (1 : Matrix (Fin 7) (Fin 7) ℂ) := by
    refine Matrix.ext (fun i j => ?_)
    rw [Matrix.one_apply]
    change (∑ k : Quad, V i k * R k j) = if i=j then 1 else 0
    rw [←total_quad]
    exact congrFun (congrFun hR i) j
  have hUR : state * Rm = Um := by rw [hm,Matrix.mul_assoc,hr,Matrix.mul_one]
  have low := Matrix.rank_mul_le_right Lm Um
  rw [hl,Matrix.rank_one,Fintype.card_fin] at low
  have low' := Matrix.rank_mul_le_left state Rm
  rw [hUR] at low'
  have high := Matrix.rank_mul_le_left Um Vm
  rw [←hm] at high
  have high' := Matrix.rank_le_card_width Um
  rw [Fintype.card_fin] at high'
  omega

theorem not_schmidt_two : ¬ PPT.Concrete.SchmidtNumberLE 2 state :=
  PPT.Example.rho_not_schmidt_two (K:=ℂ)

theorem schmidt_three_with_incidence (h : PPT.Four.OrdinaryProductGate) :
    PPT.Concrete.SchmidtNumberLE 3 state ∧ ¬ PPT.Concrete.SchmidtNumberLE 2 state :=
  ⟨four_region_from_product_incidence h state (PPT.Example.rho_ppt (K:=ℂ)),not_schmidt_two⟩

end
end PPT.EndToEnd.ConcreteExample

import PPT.Concrete.HeadPacking
import PPT.Five.HeadTransfer

/-! Exact two-sign packing at total defect δ, with p=3 on each side.
The unique large mode pays only its actual remaining defect budget. -/
namespace PPT.Concrete
open PPT.Five
open scoped BigOperators
noncomputable section

theorem mode_pack5_small {I : Type*} {S T : Finset I} {l d : I→ℝ} {a δ z : ℝ}
    (ha : a≤4) (hS : S.card≤3) (hT : T.card≤3)
    (hl : ∀ i, 0≤l i) (hlδ : ∀ i, l i≤δ)
    (hs : ∀ i, l i≤2/3)
    (hδ : (∑ i ∈ S, l i)+(∑ i ∈ T, l i)=δ)
    (hm : ∀ i, (d i)^2≤angularCost a (axisEnd (l i)))
    (hz : z≤((∑ i ∈ S, d i)^2+(∑ i ∈ T, d i)^2)/25) :
    HeadWitness a δ z := by
  let c := axisSlope a (min δ (2/3))
  have hi (i : I) : (d i)^2≤c*l i := by
    have hh := axisSlope_mono ha le_rfl (hl i) (le_min (hlδ i) (hs i)) (min_le_right δ (2/3))
    have hg := hm i
    rw [axisSlope_eq (hl i) (hs i)] at hg
    exact hg.trans (by unfold c; simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh.le (hl i))
  have hx (U : Finset I) (hU : U.card≤3) : (∑ i ∈ U, d i)^2≤3*(c*(∑ i ∈ U, l i)) := by
    have hu := Finset.sum_le_sum (s:=U) (fun i _=>hi i)
    rw [← Finset.mul_sum] at hu
    exact (mode_cauchy U d).trans (mul_le_mul (by exact_mod_cast hU) hu
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))
  have hh := add_le_add (hx S hS) (hx T hT)
  have heq : 3*(c*(∑ i ∈ S, l i)) + 3*(c*(∑ i ∈ T, l i)) = 3*δ*c := by
    rw [← hδ]
    ring
  rw [heq] at hh
  left
  rw [real_smaller]
  exact hz.trans (div_le_div_of_nonneg_right hh (by norm_num))

theorem mode_pack5_exception {I : Type*} [DecidableEq I] {S T : Finset I} {l d : I→ℝ}
    {a δ z : ℝ} (ha : a≤4) (hS : S.card≤3) (hT : T.card≤3)
    (hl : ∀ i, 0≤l i) (hd : ∀ i, 0≤d i)
    (hδ : (∑ i ∈ S, l i)+(∑ i ∈ T, l i)=δ) (hδ1 : δ<1)
    (hm : ∀ i, (d i)^2≤angularCost a (axisEnd (l i)))
    (hz : z≤((∑ i ∈ S, d i)^2+(∑ i ∈ T, d i)^2)/25)
    {j : I} (hj : j∈S) (hbig : 2/3<l j) : HeadWitness a δ z := by
  let ell := l j
  let q := δ-ell
  let V := angularCost a (axisEnd ell)
  let W := angularCost a (axisEnd q)
  let x := Real.sqrt V
  let B := ∑ i ∈ S.erase j, (d i)^2
  let C := ∑ i ∈ T, (d i)^2
  let L₁ := ∑ i ∈ S.erase j, l i
  let L₂ := ∑ i ∈ T, l i
  have hL₁ : 0≤L₁ := Finset.sum_nonneg (fun i _=>hl i)
  have hL₂ : 0≤L₂ := Finset.sum_nonneg (fun i _=>hl i)
  have hsum : L₁+ell+L₂=δ := by
    unfold L₁ L₂ ell
    rw [Finset.sum_erase_add _ _ hj,hδ]
  have hQ : L₁+L₂=q := by unfold q; linarith
  have hℓδ : ell≤δ := by linarith
  have hℓ0 : 0≤ell := hl j
  have hℓ1 : ell<1 := hℓδ.trans_lt hδ1
  have hq0 : 0≤q := hQ ▸ add_nonneg hL₁ hL₂
  have hq1 : q≤2/3 := by unfold q; linarith
  have hqℓ : q≤ell := by unfold q; linarith
  have hV : 0≤V := (angularCost_mono (axisEnd_one hℓ0 hℓ1) le_rfl le_rfl ha).1
  have hW : W≤V := (angularCost_mono (axisEnd_one hq0 (hqℓ.trans_lt hℓ1))
    (axisEnd_mono hq0 hqℓ hℓ1) le_rfl ha).2
  have hX : x^2=V := Real.sq_sqrt hV
  have hb : d j≤x := sumsq_le_root (hd j) hV (hm j)
  have hw (i : I) (hi : l i≤q) : (d i)^2≤axisSlope a q*l i := by
    have hh := axisSlope_mono ha le_rfl (hl i) hi hq1
    have hg := hm i
    rw [axisSlope_eq (hl i) (hi.trans hq1)] at hg
    exact hg.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh.le (hl i))
  have hB : 0≤B := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hC : 0≤C := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hb₁ : B≤axisSlope a q*L₁ := by
    unfold B L₁
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hu : l i≤L₁ := Finset.single_le_sum (fun j _=>hl j) hi
    exact hw i (by linarith)
  have hb₂ : C≤axisSlope a q*L₂ := by
    unfold C L₂
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hu : l i≤L₂ := Finset.single_le_sum (fun j _=>hl j) hi
    exact hw i (by linarith)
  have hBC : B+C≤W := by
    have hh := add_le_add hb₁ hb₂
    rw [← mul_add,hQ,mul_comm,← axisSlope_eq hq0 hq1] at hh
    exact hh
  have hBC' : B+C≤((3:ℝ)-1)*x^2 := by
    linarith only [hBC,hW,hX,hV]
  have hSe : ((S.erase j).card:ℝ)≤2 := by
    have hh : (S.erase j).card+1 = S.card := Finset.card_erase_add_one hj
    exact_mod_cast (show (S.erase j).card≤2 by omega)
  have hSsq : (∑ i ∈ S.erase j, d i)^2≤2*B :=
    (mode_cauchy _ _).trans (mul_le_mul_of_nonneg_right hSe hB)
  have hSroot : (∑ i ∈ S.erase j, d i)≤Real.sqrt (2*B) :=
    sumsq_le_root (Finset.sum_nonneg (fun i _ => hd i)) (by positivity) hSsq
  have hSS : (∑ i ∈ S, d i)^2≤(x+Real.sqrt (2*B))^2 := by
    apply pow_le_pow_left₀ (Finset.sum_nonneg (fun i _=> hd i)) _ 2
    rw [← Finset.sum_erase_add S d hj]
    linarith
  have hTsq : (∑ i ∈ T, d i)^2≤3*C :=
    (mode_cauchy T d).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hC)
  have hF := shoulder_fold (show (1:ℝ)<3 by norm_num) (Real.sqrt_nonneg V) hB hC hBC'
  have hF' : (x+Real.sqrt (2*B))^2+3*C≤(x+Real.sqrt (2*(B+C)))^2 := by
    simpa only [show (3:ℝ)-1=2 by norm_num] using hF
  have hFF : (x+Real.sqrt (2*(B+C)))^2 ≤ (x+Real.sqrt (2*W))^2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg V) (Real.sqrt_nonneg _))
      (add_le_add_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hBC (by norm_num))) x) 2
  right
  refine ⟨ell,hbig,hℓδ,?_⟩
  change z≤(x+Real.sqrt (2*W))^2/25
  exact hz.trans (div_le_div_of_nonneg_right ((add_le_add hSS hTsq).trans (hF'.trans hFF)) (by norm_num))

theorem mode_pack5 {I : Type*} [Fintype I] [DecidableEq I] {S T : Finset I} {l d : I→ℝ}
    {a δ z : ℝ} (ha : a≤4) (hS : S.card≤3) (hT : T.card≤3)
    (hdis : Disjoint S T) (hcover : ∀ i, i∈S ∨ i∈T)
    (hl : ∀ i, 0≤l i) (hd : ∀ i, 0≤d i)
    (hδ : (∑ i, l i)=δ) (hδ1 : δ<1)
    (hm : ∀ i, (d i)^2≤angularCost a (axisEnd (l i)))
    (hz : z≤((∑ i ∈ S, d i)^2+(∑ i ∈ T, d i)^2)/25) :
    HeadWitness a δ z := by
  have hu : S∪T=Finset.univ := by ext i; simp [hcover i]
  have hsum : (∑ i ∈ S, l i)+(∑ i ∈ T, l i)=δ := by
    rw [← Finset.sum_union hdis,hu,hδ]
  have hlδ (i : I) : l i≤δ := by
    rw [← hδ]
    exact Finset.single_le_sum (f:=l) (fun i _=>hl i) (Finset.mem_univ _)
  by_cases hsm : ∀ i, l i≤2/3
  · exact mode_pack5_small ha hS hT hl hlδ hsm hsum hm hz
  · push Not at hsm
    obtain ⟨j,hj⟩ := hsm
    obtain h₁ | h₂ := hcover j
    · exact mode_pack5_exception ha hS hT hl hd hsum hδ1 hm hz h₁ hj
    · exact mode_pack5_exception ha hT hS hl hd (by rw [add_comm]; exact hsum) hδ1 hm
        (by rwa [add_comm]) h₂ hj

end
end PPT.Concrete

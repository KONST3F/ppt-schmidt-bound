import PPT.Concrete.FiveCentered
import PPT.Concrete.FiveOneMode
import PPT.Concrete.FiveHeadPacking

/-! The two exact signed coefficient bands bound the measured derivative. -/
namespace PPT.Concrete.FiveParameters

open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Bridge.ResolventCount PPT.Singular PPT.Analytic PPT.Trace TestMean
open scoped BigOperators ComplexConjugate
noncomputable section

variable {P : NormalizedPencil 5} (S : FiveParameters P)

theorem sum_mode_defects : (∑ i : Fin 5, modeDefect5 (P.z i)) = S.controls.δ := by
  rw [S.delta_eq]
  have h := S.disk.2.2.1
  simpa only [total_fin_R,modeDefect5,sub_sub_cancel] using h

include S in
theorem mode_defect_nonneg (i : Fin 5) : 0 ≤ modeDefect5 (P.z i) := by
  have hh := (S.eig_parts i).2
  unfold modeDefect5
  rw [(magnitude_laws _).2.2.2.1]
  nlinarith [sq_nonneg (P.z i).im]

include S in
theorem mode_defect_lt_one (i : Fin 5) : modeDefect5 (P.z i) < 1 := by
  have hh := Finset.single_le_sum (f:=fun i => modeDefect5 (P.z i))
    (fun j _ => S.mode_defect_nonneg j) (Finset.mem_univ i)
  rw [S.sum_mode_defects] at hh
  linarith [S.controls.delta.2]

include S in
theorem mode_cost_nonneg {a : ℝ} (ha : a≤4) (i : Fin 5) :
    0 ≤ modeCost5 a (P.z i) := by
  let l := modeDefect5 (P.z i)
  have hl := PPT.Five.axisEnd_one (S.mode_defect_nonneg i) (S.mode_defect_lt_one i)
  exact (PPT.Five.angularCost_mono hl (le_refl _) (le_refl a) ha).1

def costRoot5 (a : ℝ) (i : Fin 5) : ℝ := Real.sqrt (modeCost5 a (P.z i))

def headSum5 (a : ℝ) : ℝ :=
  ((∑ i ∈ signSet S.balanced.side false, costRoot5 (P := P) a i)^2 +
    (∑ i ∈ signSet S.balanced.side true, costRoot5 (P := P) a i)^2)/25

theorem sign_count5 (hv : S.v=1) (q : Bool) : (signSet S.balanced.side q).card ≤ 3 := by
  have hh := S.imbalance_square
  rw [hv] at hh
  exact signSet_bound S.balanced.side hh q

theorem weight5_bounds : 0 ≤ PPT.Five.weight5 S.controls.β ∧ PPT.Five.weight5 S.controls.β ≤ 4 := by
  let b := S.controls.β
  have hb := S.controls.beta
  have hrs : 0 ≤ 8*(1-b/2)*(1-b/2)*26/36-2 := by
    change 0 ≤ b ∧ b ≤ 1/4 at hb
    nlinarith [sq_nonneg b]
  change 0 ≤ PPT.Five.weight5 b ∧ PPT.Five.weight5 b ≤ 4
  unfold PPT.Five.weight5 PPT.Finite.smaller
  split <;> constructor <;> linarith

theorem head_upper5 (a : ℝ) (ha : 0≤a) (ha' : a≤4) :
    S.balanced.derivative S.angleTurn ≤ S.headSum5 a+a*(S.balanced.T-S.balanced.J) := by
  let H := S.balanced
  let A := ordinaryAngles
  let e := H.side
  let b := costRoot5 (P:=P) a
  let X := firstSum A S.signed_side
  let Y := secondSum A S.signed_side
  have single (q : Bool) (N : Nat) :
      headPartial complexCoordinates.toReadout (X q) a N ≤ (∑ i ∈ signSet e q, b i)^2 := by
    unfold X firstSum
    have hh := head_band_pack (signSet e q) (chooseFirst A S.signed_side q)
      (a:=a) (q:=1) ha' (by norm_num) b (fun i _ => Real.sqrt_nonneg _) N
    simp only [one_mul] at hh
    apply hh
    intro i hi
    have he : (fun i : Fin 5 => positiveSide (complexCoordinates.re (P.z i))) i = q :=
      (Finset.mem_filter.mp hi).2
    unfold chooseFirst
    rw [dite_eq_left he]
    have hu : Complex.normSq (P.z i) ≤ 1 := by
      have hh := (S.eig_parts i).2
      rw [Complex.normSq_apply]; simpa only [pow_two] using hh
    have hq : Angles.Side complexCoordinates q (P.z i) := by
      have hh := S.signed_side i
      rw [show positiveSide (complexCoordinates.re (P.z i)) = q from he] at hh
      exact hh
    have ho := one_mode_partial5 A hq a ha ha' hu (S.mode_defect_lt_one i) N
    change _ ≤ (Real.sqrt (modeCost5 a (P.z i)))^2
    rw [Real.sq_sqrt (S.mode_cost_nonneg ha' i)]
    exact ho
  have hboth : bothEnergy A complexCoordinates.toReadout X Y a 0 ≤
      (∑ i ∈ signSet e false, b i)^2+(∑ i ∈ signSet e true, b i)^2 :=
    both_head_le A complexCoordinates.toReadout X Y realArch (sumsRelated A S.signed_side)
      ha (sumSecondDecay A S.signed_side) (fun N => add_le_add (single false N) (single true N))
  have hscaled := mul_le_mul_of_nonneg_left hboth (sq_nonneg (1/5:ℝ))
  have hcenter := S.centered_head_energy5 a
  have hcalc :
      (1/5:ℝ)^2*((∑ i ∈ signSet e false, b i)^2+(∑ i ∈ signSet e true, b i)^2)=S.headSum5 a := by
    unfold headSum5
    dsimp only [e,H,b]
    ring
  change _ ≤ _ at hscaled
  rw [hcalc] at hscaled
  change H.derivative S.angleTurn-a*(H.T-H.J) =
    (1/5:ℝ)^2*bothEnergy A complexCoordinates.toReadout X Y a 0 at hcenter
  linarith

theorem head_witness5 (hv : S.v=1) (a : ℝ) (ha : a≤4) :
    PPT.Five.HeadWitness a S.controls.δ (S.headSum5 a) := by
  let e := S.balanced.side
  exact mode_pack5 (I:=Fin 5) (S:=signSet e false) (T:=signSet e true)
    (l:=fun i => modeDefect5 (P.z i)) (d:=costRoot5 (P:=P) a) ha
    (S.sign_count5 hv false) (S.sign_count5 hv true)
    (sideSet_disjoint e) (sideSet_cover e) S.mode_defect_nonneg
    (fun i => Real.sqrt_nonneg _) S.sum_mode_defects (by linarith [S.controls.delta.2])
    (fun i => le_of_eq (Real.sq_sqrt (S.mode_cost_nonneg ha i))) (le_refl _)

theorem measured_head5 (hv : S.v=1) :
    let a := PPT.Five.weight5 S.controls.β
    let z := S.headSum5 a
    PPT.Five.HeadWitness a S.controls.δ z ∧
      S.balanced.derivative S.angleTurn ≤ z+a*(S.balanced.T-S.balanced.J) :=
  ⟨S.head_witness5 hv _ S.weight5_bounds.2,S.head_upper5 _ S.weight5_bounds.1 S.weight5_bounds.2⟩

end
end PPT.Concrete.FiveParameters


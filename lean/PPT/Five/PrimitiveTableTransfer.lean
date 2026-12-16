
import PPT.Five.HeadTransfer
import PPT.Five.PrimitiveCore

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (ev ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_lit ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev10 ev11 ev14 ev16 ev100
  ev_le ev_lt ev_nonneg ev_pos of_ev_nn larger smaller Roots Bound)
open PPT.Finite.Roots
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Roots R]

private theorem ev8p : (ev 8 : R)=8 := ev_lit 8
private theorem ev15p : (ev 15 : R)=15 := ev_lit 15
private theorem ev128p : (ev 128 : R)=128 := ev_lit 128
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev8p ev10 ev11 ev14 ev15p ev16 ev100 ev128p

def primL (a : Rat) := 1-a*a
def primSH (a : Rat) := hi (1-primL a/2)
def primSL (a : Rat) := lo (1-primL a/2)
def primAt (a : Rat) (j : Nat) := a+(primSH a-a)*(j:Rat)/128
def primN (L x : Rat) := L-2*x+2*x*x
def primD (L x : Rat) := L+2*x+2*x*x
def primV (L x : Rat) := 4*L/x-1/2+8*x
def primBase (a : Rat) :=
  max (7/16) (hi (4*primL a+15/2)/(2*(1+primSL a)^2))
def primCell (a : Rat) (j : Nat) : Rat :=
  let L := primL a
  let x := primAt a j
  let y := primAt a (j+1)
  max (primN L x) (primN L y)/(3*L)*(1/(1+x)+1/(primD L x))*
    hi (max (primV L x) (primV L y))

theorem primitiveQ_eq5 (a : Rat) :
    primitiveQ a = (List.range 128).foldl (fun u j => max u (primCell a j)) (primBase a) := by rfl

theorem primitive_table_data5 {i : Nat} {b : Rat} (h : primitiveTable i = some b) :
    (1/4 ≤ frac i) ∧ (frac i ≤ 7/10) ∧ (7/16 ≤ b) := by
  unfold primitiveTable at h
  split at h
  all_goals first
    | simp only [Option.some.injEq] at h
      subst b
      decide +kernel
    | cases h

theorem cell_of_table5 {i : Nat} {b : Rat} (h : primitiveTable i=some b) {j : Nat} (hj : j<128) :
    primCell (frac i) j ≤ b := by
  have H := primitiveTable_sound i b h
  rw [primitiveQ_eq5] at H
  exact le_trans (foldMax_mem _ _ _ (List.mem_range.mpr hj) _) H

theorem base_of_table5 {i : Nat} {b : Rat} (h : primitiveTable i=some b) :
    primBase (frac i) ≤ b := by
  have H := primitiveTable_sound i b h
  rw [primitiveQ_eq5] at H
  exact le_trans (foldMax_start _ _ _) H

def Envelope5 (a L B₀ s : R) : Prop :=
  (∃ RB : R, 0≤RB ∧ 8*L+15≤2*RB^2 ∧ RB≤2*(1+s)^2*B₀) ∧
  ∀ x : R, a≤x → x≤s →
    ∃ RL : R, 0≤RL ∧ 2*PPT.D5.Primitive.rad L x≤2*RL^2+1 ∧ PPT.D5.Primitive.pref3 x L*RL≤3*B₀

theorem table_envelope5 {i : Nat} {b : Rat} (h : primitiveTable i=some b) :
    Envelope5 (ev (frac i):R) (ev (primL (frac i))) (ev b)
      (root (1-ev (primL (frac i))/2)) := by
  let a := frac i
  let L := primL a
  let s := root (1-(ev L:R)/2)
  have ⟨hl,hu,hb⟩ := primitive_table_data5 h
  have hl' : 1/4 ≤ (ev a:R) := by simpa [a] using ev_le (R:=R) hl
  have hu' : (ev a:R) ≤ 7/10 := by simpa [a] using ev_le (R:=R) hu
  have hL0 : 0 < L := by
    unfold L primL a
    have H := mul_nonneg (show 0≤7/10-frac i by grind) (show 0≤7/10+frac i by grind)
    grind
  have hL0' : 0 < (ev L:R) := ev_pos hL0
  have hL1 : (ev L:R) ≤ 1 := by unfold L primL; simp; have := sq_nonneg (a:=(ev a:R)); grind
  have hL2 : (1/2:R) ≤ ev L := by
    unfold L primL
    simp
    have := mul_nonneg (show (0:R)≤7/10-ev a by grind) (show (0:R)≤7/10+ev a by grind)
    grind
  have hq : 0 ≤ 1-L/2 := by
    unfold L primL
    have := sq_nonneg (a:=a)
    grind
  have hq' : (0:R)≤1-ev L/2 := by grind
  have hs_lo : Bound (ev (primSL a)) s := by
    unfold primSL s L
    exact lo_bound5 hq (by simp)
  have hs_hi : Bound s (ev (primSH a)) := by
    unfold primSH s L
    exact hi_bound5 ⟨hq',by simp⟩
  have hb' : (0:R) ≤ ev b := ev_nonneg (by grind)
  change Envelope5 (ev a) (ev L) (ev b) s
  constructor
  · let Q := 4*L+15/2
    have hQ : Bound (4*ev L+15/2:R) (ev Q) := by
      unfold Q; simp
      exact PPT.Finite.same (by grind)
    let RB : R := ev (hi Q)
    have hB := hi_bound5 hQ
    refine ⟨RB,hB.hi,?_,?_⟩
    · have hS := PPT.Finite.le_sq (nn _) hB.le
      rw [sq _ hQ.nn] at hS
      change 8*ev L+15 ≤ 2*RB^2
      grind
    · have Hu := base_of_table5 h
      have hh : hi Q/(2*(1+primSL a)^2) ≤ primBase a := by
        unfold primBase Q L
        rw [Rat.max_def]; split <;> grind
      have H := ev_le (R:=R) (le_trans hh Hu)
      have hd : (0:R) < 2*(1+ev (primSL a))^2 := by
        have hg := hs_lo.nn
        exact mul_pos (by grind) (sq_pos (by grind))
      have H' : RB/(2*(1+ev (primSL a))^2) ≤ ev b := by simpa [RB] using H
      have hj := (PPT.Finite.div_le hd).mp H'
      have hs := PPT.Finite.le_sq (show (0:R)≤1+ev (primSL a) by have := hs_lo.nn; grind)
        (show 1+ev (primSL a)≤1+s by have := hs_lo.le; grind)
      have hs2 := mul_le_mul_of_nonneg_right hs (show (0:R) ≤ 2*ev b by grind)
      grind
  · intro x hx hxs
    let X : Nat → R := fun j => ev (primAt a j)
    have H0 : X 0 = ev a := by unfold X primAt; simp; grind
    have H128 : X (127+1) = ev (primSH a) := by unfold X primAt; simp; grind
    obtain ⟨j,hj,hleft,hright⟩ := chain_interval X x 127 (by rw [H0]; exact hx)
      (by rw [H128]; exact le_trans hxs hs_hi.le)
    have hj' : j<128 := by omega
    let A := primAt a j
    let B := primAt a (j+1)
    have hAx : (ev A:R) ≤ x := hleft
    have hxB : x ≤ (ev B:R) := hright
    have hA0 : 0 < A := by
      have hAs' : (ev a:R)≤ev (primSH a) := le_trans hx (le_trans hxs hs_hi.le)
      have hAs0 := of_ev_nn (show (0:R) ≤ ev (primSH a-a) by simp; grind)
      have hAs : a ≤ primSH a := by grind
      unfold A primAt
      have hCa := Rat.natCast_nonneg (a:=j)
      have hRatio := PPT.Finite.nn_div (mul_nonneg (show 0≤primSH a-a by grind) hCa) (show (0:Rat)<128 by decide +kernel)
      grind
    have hAR : (0:R)<ev A := ev_pos hA0
    have hB0 : 0 < (ev B:R) := by grind
    have hx0 : 0 < x := by grind
    have hNx : 0 ≤ PPT.D5.Primitive.N x (ev L) := by
      have H := sq_nonneg (a:=2*x-1)
      unfold PPT.D5.Primitive.N PPT.D5.Primitive.A
      grind
    let NB := max (primN L A) (primN L B)
    let VR := max (primV L A) (primV L B)
    let RL : R := ev (hi VR)
    have identN (u : Rat) : PPT.D5.Primitive.N (ev u:R) (ev L) = ev (primN L u) := by
      unfold PPT.D5.Primitive.N PPT.D5.Primitive.A primN
      simp only [ev_add,ev_sub,ev_mul,ev2]
      grind
    have hNA : PPT.D5.Primitive.N (ev A:R) (ev L) ≤ ev NB := by
      unfold NB
      rw [identN,ev_max]
      unfold larger
      split <;> grind
    have hNB : PPT.D5.Primitive.N (ev B:R) (ev L) ≤ ev NB := by
      unfold NB
      rw [identN,ev_max]
      unfold larger
      split <;> grind
    have hP := PPT.D5.Primitive.pref_interval hAR hL0' hAx hxB hNx hNA hNB
    have hV : PPT.D5.Primitive.rad (ev L:R) x-1/2 ≤ ev VR := by
      obtain H|H := PPT.D5.Primitive.rad_endpoints (l:=ev L) hAR hAx hxB
      · unfold VR primV
        simp only [ev_max,ev_add,ev_sub,ev_mul,ev_div,ev8p,ev4,ev1,ev2]
        unfold larger PPT.D5.Primitive.rad at *
        simp only [Lean.Grind.Field.div_eq_mul_inv]
        split <;> grind
      · unfold VR primV
        simp only [ev_max,ev_add,ev_sub,ev_mul,ev_div,ev8p,ev4,ev1,ev2]
        unfold larger PPT.D5.Primitive.rad at *
        simp only [Lean.Grind.Field.div_eq_mul_inv]
        split <;> grind
    have hV0 : 0≤PPT.D5.Primitive.rad (ev L:R) x-1/2 := by
      have H := mul_nonneg (show (0:R)≤4*ev L by grind) (inv_nonneg_iff.mpr (le_of_lt hx0))
      unfold PPT.D5.Primitive.rad
      grind
    have hRL := hi_bound5 (show Bound (PPT.D5.Primitive.rad (ev L:R) x-1/2) (ev VR) from ⟨hV0,hV⟩)
    refine ⟨RL,hRL.hi,?_,?_⟩
    · have H := PPT.Finite.le_sq hRL.nn hRL.le
      rw [sq _ hV0] at H
      change 2*PPT.D5.Primitive.rad (ev L) x≤2*RL^2+1
      grind
    · have hTest := ev_le (R:=R) (cell_of_table5 h hj')
      have hC : (ev NB/((3:R)*ev L))*(1/(1+ev A)+1/(ev L+2*ev A+2*ev A*ev A))*RL ≤ ev b := by
        simpa [primCell,primD,a,L,A,B,NB,VR,RL] using hTest
      have hPres : PPT.D5.Primitive.pref3 x (ev L)*RL ≤
          ((ev NB*(ev L)⁻¹)*((1+ev A)⁻¹+(PPT.D5.Primitive.D (ev A) (ev L))⁻¹))*RL :=
        mul_le_mul_of_nonneg_right hP hRL.hi
      have hDE : PPT.D5.Primitive.D (ev A:R) (ev L) = ev L+2*ev A+2*ev A*ev A := by
        unfold PPT.D5.Primitive.D PPT.D5.Primitive.B
        grind
      have hId : ((ev NB*(ev L)⁻¹)*((1+ev A)⁻¹+(PPT.D5.Primitive.D (ev A) (ev L))⁻¹))*RL =
         3*((ev NB/((3:R)*ev L))*(1/(1+ev A)+1/(ev L+2*ev A+2*ev A*ev A))*RL) := by
        rw [hDE]
        simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
        have := Lean.Grind.Field.mul_inv_cancel (show (3:R)≠0 by grind)
        grind
      rw [hId] at hPres
      exact le_trans hPres (mul_le_mul_of_nonneg_left hC (show (0:R)≤3 by grind))

#print axioms primitiveQ_eq5
#print axioms primitive_table_data5
#print axioms table_envelope5
end
end PPT.Five


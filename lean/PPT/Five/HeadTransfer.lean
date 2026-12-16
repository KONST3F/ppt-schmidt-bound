import PPT.Five.DomainTransfer
import PPT.Five.HeadCore

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (ev ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_lit ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev10 ev11 ev14 ev16 ev32 ev73 ev87 ev100 ev204 ev368 ev739 ev1000
  ev_le ev_lt ev_nonneg of_ev_nn larger smaller asCut Roots Bound same)
open PPT.Finite.Roots
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev10 ev11 ev14 ev16 ev32 ev73 ev87 ev100 ev204 ev368 ev739 ev1000
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Roots R]

theorem lo_pos_of_fifteenth {q : Rat} (h : 1/15 ≤ q) : 0 < lo q := by
  obtain ⟨hl,_,hh⟩ := root_enclosure q (by grind)
  apply Classical.byContradiction
  intro hp
  have he : lo q = 0 := by grind
  unfold lo at he
  have hz : (tick q : Int)=0 := (Rat.mkRat_eq_zero (show scale≠0 by decide)).mp he
  have hz' : tick q = 0 := by omega
  have hhi : hi q = mkRat 1 scale := by simp [hi,hz']
  rw [hhi] at hh
  have hsmall : mkRat 1 scale * mkRat 1 scale < (1/15:Rat) := by decide +kernel
  grind

/-- Outward square-root bounds lift a single mode's sharpened cost. -/
theorem head_cost_transfer {A l : R} {Aq L : Rat}
    (hA : A ≤ 4) (hAq : (ev Aq : R) ≤ A)
    (hl : 0 ≤ l) (hLL : l ≤ ev L) (hL : L ≤ 14/15) :
    angularCost A (axisEnd l) ≤ ev (headCost Aq L) := by
  have hL0 : 0 ≤ L := of_ev_nn (le_trans hl hLL)
  have hLe0 := ev_lt (R:=R) (show L < 1 by grind)
  rw [ev1] at hLe0
  have hLe : (ev L:R) < 1 := hLe0
  have hlt : l < 1 := by grind
  by_cases hLz : L=0
  · subst L
    rw [ev0] at hLL
    have hlz : l=0 := by grind
    subst l
    have h1 : root (1:R)=1 := by
      have hh := nn (1:R)
      have hs := sq (1:R) (by grind)
      exact le_antisymm (PPT.Finite.of_sq (by grind) (by grind))
        (PPT.Finite.of_sq hh (by grind))
    unfold headCost
    simp only [ite_true,ev0]
    rw [axisEnd_small (by grind) (by grind)]
    unfold axisEnd0 axisS angularCost
    have he : (1-(0:R)/2)=1 := by grind
    rw [he,h1]
    grind
  · have hLp : 0 < L := by grind
    let Vq := max ((2-L)/(2*lo (1-L))) (1/(lo (1-L/2)))
    have hd0 : 0 < lo (1-L/2) := lo_pos_of_fifteenth (by grind)
    have hd1 : 0 < lo (1-L) := lo_pos_of_fifteenth (by grind)
    have hWant0 : Bound (axisEnd0 (ev L : R)) (ev (1/(lo (1-L/2)))) := by
      have he := lo_bound5 (R := R) (q := 1-L/2) (by grind) (show
        (ev (1-L/2):R) ≤ 1-ev L/2 by simp <;> grind)
      have hup := (same (show (0:R) ≤ 1 by grind)).div ((by simpa only [ev0] using ev_lt (R:=R) hd0)) he.le
      simpa only [axisEnd0,axisS,ev_div,ev1] using hup
    have hWant1 : Bound (axisEnd1 (ev L : R)) (ev ((2-L)/(2*lo (1-L)))) := by
      have he := lo_bound5 (R := R) (q := 1-L) (by grind) (show
        (ev (1-L):R) ≤ 1-ev L by simp <;> grind)
      have hden := mul_pos (show (0:R)<2 by grind) ((by simpa only [ev0] using ev_lt (R:=R) hd1))
      have hdle := mul_le_mul_of_nonneg_left he.le (show (0:R)≤2 by grind)
      have hn := same (show (0:R)≤2-ev L by grind)
      have hu := hn.div hden hdle
      simpa only [axisEnd1,ev_sub,ev_mul,ev_div,ev2] using hu
    have hh := hWant1.max hWant0
    have hVL : axisEnd (ev L : R) ≤ ev Vq := by
      unfold Vq
      rw [ev_max]
      have h1 := hh.le
      unfold axisEnd larger at *
      split <;> split <;> have := hWant0.le <;> have := hWant1.le <;> grind
    have hVM := axisEnd_mono hl hLL hLe
    have result := (angularCost_mono (axisEnd_one hl hlt) (le_trans hVM hVL) hAq hA).2
    simpa [headCost,hLz,Vq,angularCost] using result

/-- Closed coverage of a chain of adjacent intervals; monotonicity of the
endpoints is not needed for this implication. -/
theorem chain_interval (f : Nat → R) (x : R) (n : Nat)
    (ha : f 0 ≤ x) (hb : x ≤ f (n+1)) :
    ∃ i ≤ n, f i ≤ x ∧ x ≤ f (i+1) := by
  induction n with
  | zero => exact ⟨0,by omega,ha,hb⟩
  | succ n ih =>
    by_cases h : x ≤ f (n+1)
    · obtain ⟨i,hi,hl,hr⟩ := ih h
      exact ⟨i,by omega,hl,hr⟩
    · exact ⟨n+1,by omega,by grind,hb⟩

private theorem le_max1 (x y : Rat) : x ≤ max x y := by rw [Rat.max_def]; split <;> grind
private theorem le_max2 (x y : Rat) : y ≤ max x y := by rw [Rat.max_def]; split <;> grind

theorem foldMax_start (g : Nat → Rat) (l : List Nat) (u : Rat) :
    u ≤ l.foldl (fun u i => max u (g i)) u := by
  induction l generalizing u with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons]
    exact le_trans (le_max1 u (g i)) (ih _)

theorem foldMax_mem (g : Nat → Rat) (l : List Nat) (i : Nat)
    (h : i ∈ l) (u : Rat) :
    g i ≤ l.foldl (fun u j => max u (g j)) u := by
  induction l generalizing u with
  | nil => simp at h
  | cons j l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with he|hl
    · subst j
      exact le_trans (le_max2 u (g i)) (foldMax_start g l _)
    · exact ih hl _

def cutQ5 (q : Rat) := min q (2/3)
def binL (q : Rat) (i : Nat) := cutQ5 q+(q-cutQ5 q)*(i:Rat)/16
def binE (q : Rat) (i : Nat) := (q-cutQ5 q)*((16-i:Nat):Rat)/16
def headAq5 (u : Rat) := min 4 (8*u*u*26/36-2)

def headBase5 (u q : Rat) : Rat :=
    if cutQ5 q=0 then 0 else 3*q*headCost (headAq5 u) (cutQ5 q)/(25*cutQ5 q)

def headBin5 (u q : Rat) (i : Nat) : Rat :=
    (hi (headCost (headAq5 u) (binL q (i+1)))+
      hi (2*headCost (headAq5 u) (binE q i)))^2/25

theorem headBound1_eq (u q : Rat) :
    headBound 1 u q =
      if q ≤ cutQ5 q then headBase5 u q else
      (List.range 16).foldl (fun acc i => max acc (headBin5 u q i)) (headBase5 u q) := by
  have hj : (25+((1:Nat):Rat)^2) = 26 := by decide +kernel
  have hp : (((5+1)/2 : Nat) : Rat)=3 := by decide +kernel
  have hj' : (26:Rat)+10=36 := by decide +kernel
  have hp' : (3:Rat)-1=2 := by decide +kernel
  simp only [headBound, headBase5, headBin5, headAq5, binL, binE,
    cutQ5, hj, hp, hj', hp']
  rfl

theorem base_to_head (u q : Rat) : headBase5 u q ≤ headBound 1 u q := by
  rw [headBound1_eq]
  split
  · grind
  · exact foldMax_start _ _ _

theorem bin_to_head (u q : Rat) (i : Nat) (hi : i<16) (hq : 2/3 < q) :
    headBin5 u q i ≤ headBound 1 u q := by
  rw [headBound1_eq]
  have hc : cutQ5 q = 2/3 := by unfold cutQ5; rw [Rat.min_def]; split <;> grind
  have hnot : ¬ q ≤ cutQ5 q := by rw [hc]; grind
  rw [ite_eq_right hnot]
  exact foldMax_mem _ _ i (List.mem_range.mpr hi) _

/-- This is the unrounded head estimate already obtained from the sign-split
Fourier energies. Nonexceptional uses the small-mode slope; exceptional
records the unique large defect, not the two overestimates independently. -/
def HeadWitness (A delta z : R) : Prop :=
  z ≤ 3*delta*axisSlope A (smaller delta (2/3))/25 ∨
    ∃ ell, 2/3 < ell ∧ ell ≤ delta ∧
      z ≤ (root (angularCost A (axisEnd ell))+
        root (2*angularCost A (axisEnd (delta-ell))))^2/25

private theorem ev15h : (ev 15 : R)=15 := PPT.Finite.ev_lit 15
private theorem ev25h : (ev 25 : R)=25 := PPT.Finite.ev_lit 25
private theorem ev26h : (ev 26 : R)=26 := PPT.Finite.ev_lit 26
private theorem ev36h : (ev 36 : R)=36 := PPT.Finite.ev_lit 36
attribute [local simp] ev15h ev25h ev26h ev36h

theorem head_transfer5 {u q : Rat} {A δ z : R} (hA : A ≤ 4)
    (hAq : (ev (headAq5 u):R) ≤ A)
    (hδ : 0 ≤ δ) (hδq : δ ≤ ev q) (hq : q ≤ 14/15)
    (h : HeadWitness A δ z) : z ≤ ev (headBound 1 u q) := by
  have hq0 := of_ev_nn (le_trans hδ hδq)
  have hc : (ev (cutQ5 q):R) = smaller (ev q) (2/3) := by simp [cutQ5]
  rcases h with hn|⟨ell,hell,hellδ,hz⟩
  · by_cases hc0 : cutQ5 q=0
    · have hqz : q=0 := by
        unfold cutQ5 at hc0
        rw [Rat.min_def] at hc0
        split at hc0 <;> grind
      have hδz : δ=0 := by rw [hqz,ev0] at hδq; grind
      rw [hδz] at hn
      have hb : headBase5 u q=0 := by simp [headBase5,hc0]
      have hbase := ev_le (R:=R) (base_to_head u q)
      rw [hb,ev0] at hbase
      grind
    · let cR : R := ev (cutQ5 q)
      let deltaCut := smaller δ (2/3)
      have hcg : 0 < cutQ5 q := by
        have hn : 0 ≤ cutQ5 q := by
          unfold cutQ5
          rw [Rat.min_def]
          split <;> grind
        grind
      have hcr : (0:R)<cR := by simpa only [ev0] using ev_lt (R:=R) hcg
      have hcut : (cutQ5 q:Rat)≤2/3 := by unfold cutQ5; rw [Rat.min_def]; split <;> grind
      have hcr2 : cR≤2/3 := by
        have htmp := ev_le (R:=R) hcut
        simpa [cR] using htmp
      have hdc0 : (0:R)≤deltaCut := by unfold deltaCut smaller; split <;> grind
      have hdcle : deltaCut ≤ cR := by
        dsimp only [deltaCut,cR]; rw [hc]
        unfold smaller
        split <;> split <;> grind
      have hsl := axisSlope_mono hA hAq hdc0 hdcle hcr2
      have hcz := axisSlope_eq (A:=ev (headAq5 u)) (le_of_lt hcr) hcr2
      have hAqr : headAq5 u≤4 := by unfold headAq5; rw [Rat.min_def]; split <;> grind
      have hAqR : (ev (headAq5 u):R)≤4 := by simpa only [ev4] using ev_le (R:=R) hAqr
      have he := head_cost_transfer (A:=ev (headAq5 u)) (Aq:=headAq5 u)
        (l:=cR) (L:=cutQ5 q) hAqR
        (by grind) (le_of_lt hcr) (by grind) (by grind)
      rw [hcz] at he
      have hcoef : axisSlope (ev (headAq5 u)) cR ≤ ev (headCost (headAq5 u) (cutQ5 q))/cR :=
        (PPT.Finite.le_div hcr).mpr (by grind)
      have hfinal := le_trans hsl.le hcoef
      have hprod1 := mul_le_mul_of_nonneg_right hδq hsl.nn
      have hprod2 := mul_le_mul_of_nonneg_left hfinal (ev_nonneg (R:=R) hq0)
      have hbase : z ≤ ev (headBase5 u q) := by
        unfold headBase5
        rw [ite_eq_right hc0]
        simp only [ev_add,ev_mul,ev_div,ev3,ev25h]
        change z ≤ 3*ev q*ev (headCost (headAq5 u) (cutQ5 q))/(25*cR)
        change z ≤ 3*δ*axisSlope A deltaCut/25 at hn
        have hp : (0:R)<25 := by grind
        have hstep : δ*axisSlope A deltaCut ≤ ev q*(ev (headCost (headAq5 u) (cutQ5 q))/cR) :=
          le_trans hprod1 hprod2
        apply le_trans hn
        apply (PPT.Finite.le_div (mul_pos hp hcr)).mpr
        have h25 := Field.div_mul_cancel (x:=3*δ*axisSlope A deltaCut)
          (show (25:R)≠0 by grind)
        have hC := Field.div_mul_cancel (x:=ev (headCost (headAq5 u) (cutQ5 q)))
          (show cR≠0 by grind)
        have H := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hstep (show (0:R)≤3 by grind)) (le_of_lt hcr)
        grind
      exact le_trans hbase (ev_le (base_to_head u q))
  · have hq' := of_ev_nn (show (0:R) ≤ ev (q-2/3) by
        simp; grind)
    have hqpos : 2/3<q := by
      by_cases hh : q≤2/3
      · have hb := ev_le (R:=R) hh
        simp at hb
        grind
      · grind
    have hcq : cutQ5 q=2/3 := by unfold cutQ5; rw [Rat.min_def]; split <;> grind
    let F0 : Nat → R := fun i => ev (binL q i)
    have H0 : F0 0 = 2/3 := by unfold F0 binL; rw [hcq]; simp; grind
    have H16 : F0 (15+1) = ev q := by
      unfold F0 binL
      rw [hcq]
      simp only [ev_add,ev_sub,ev_mul,ev_div,ev_nat,ev2,ev3,ev16]
      grind
    obtain ⟨i,hi,hlo,hhi⟩ := chain_interval F0 ell 15 (by rw [H0]; grind)
      (by rw [H16]; grind)
    have hie : i<16 := by omega
    change ev (binL q i)≤ell at hlo
    change ell≤ev (binL q (i+1)) at hhi
    have hlen : binL q (i+1)≤q := by
      unfold binL
      rw [hcq]
      have hi' : ((i+1:Nat):Rat)≤16 := by
        simpa only [Rat.natCast_ofNat] using natCast_le_natCast_of_le (R:=Rat) (i+1) 16 (by omega)
      have hm := mul_le_mul_of_nonneg_left hi' hq'
      grind
    have hEr : binE q i≤q := by
      unfold binE
      rw [hcq]
      have hi' : ((16-i:Nat):Rat)≤16 := by
        simpa only [Rat.natCast_ofNat] using natCast_le_natCast_of_le (R:=Rat) (16-i) 16 (by omega)
      have hm := mul_le_mul_of_nonneg_left hi' hq'
      grind
    have heq : (ev (binE q i):R) = ev q-ev (binL q i) := by
      unfold binE binL
      rw [hcq]
      have hi' : (16-i)+i=16 := by omega
      have he' := congrArg (fun n : Nat => (n:R)) hi'
      rw [Semiring.natCast_add] at he'
      simp only [ev_add,ev_sub,ev_mul,ev_div,ev_nat,ev2,ev3,ev16]
      grind
    have hb1 := head_cost_transfer hA hAq (show 0≤ell by grind) hhi (le_trans hlen hq)
    have hb2 := head_cost_transfer hA hAq (show 0≤δ-ell by grind)
      (show δ-ell≤ev (binE q i) by rw [heq]; grind) (le_trans hEr hq)
    have hqRl := ev_lt (R:=R) (show q<1 by grind)
    rw [ev1] at hqRl
    have hc1 := (angularCost_mono (axisEnd_one (show 0≤ell by grind)
      (show ell<1 by grind)) (show axisEnd ell≤axisEnd ell by grind)
      (show A≤A by grind) hA).1
    have hc2 := (angularCost_mono (axisEnd_one (show 0≤δ-ell by grind)
      (show δ-ell<1 by grind)) (show axisEnd (δ-ell)≤axisEnd (δ-ell) by grind)
      (show A≤A by grind) hA).1
    have rt1 := hi_bound5 (show Bound (angularCost A (axisEnd ell))
        (ev (headCost (headAq5 u) (binL q (i+1)))) from ⟨hc1,hb1⟩)
    have hb2' : 2*angularCost A (axisEnd (δ-ell)) ≤
        ev (2*headCost (headAq5 u) (binE q i)) := by
      simp; exact mul_le_mul_of_nonneg_left hb2 (by grind)
    have rt2 := hi_bound5 (show Bound (2*angularCost A (axisEnd (δ-ell)))
        (ev (2*headCost (headAq5 u) (binE q i))) from ⟨mul_nonneg (by grind) hc2,hb2'⟩)
    have H := ((rt1.add rt2).sq.scale (show (0:R)<25 by grind)).le
    have hbin : z ≤ ev (headBin5 u q i) := by
      simpa only [headBin5,ev_add,ev_div,ev_pow,ev25h] using le_trans hz H
    exact le_trans hbin (ev_le (bin_to_head u q i hie hqpos))

#print axioms chain_interval
#print axioms head_transfer5

#print axioms lo_pos_of_fifteenth
#print axioms head_cost_transfer
end
end PPT.Five


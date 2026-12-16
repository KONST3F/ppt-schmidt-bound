import PPT.Finite.Base

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (Roots Bound smaller larger same root_mono le_sq of_sq nn_div mono_div pos_div)
open PPT.Finite.Roots
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def angularCost (A u : R) : R := (u-1)*(4*u*(u+1)-2*A)

theorem angularCost_mono {A B u v : R} (h₁ : 1 ≤ u) (hu : u ≤ v)
    (hB : B ≤ A) (hA : A ≤ 4) :
    0 ≤ angularCost A u ∧ angularCost A u ≤ angularCost B v := by
  have hp := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ u+1 by grind)
  have hz : 0 ≤ 4*u*(u+1)-2*A := by grind
  have huv := mul_le_mul_of_nonneg_right hu (show 0 ≤ u+1 by grind)
  have hvu := mul_le_mul_of_nonneg_left (show u+1 ≤ v+1 by grind) (show 0 ≤ v by grind)
  have hg : 4*u*(u+1)-2*A ≤ 4*v*(v+1)-2*B := by grind
  unfold angularCost
  exact ⟨mul_nonneg (by grind) hz,
    le_trans (mul_le_mul_of_nonneg_right (show u-1 ≤ v-1 by grind) hz)
      (mul_le_mul_of_nonneg_left hg (by grind))⟩

/-- Fixed defect: convex secant bounds the quadratic numerator after clearing the common denominator. -/
theorem endpoint_quad {l h M : R} (hh : 0 ≤ h) (hhL : h ≤ l)
    (h0 : (2:R)^2 ≤ 4*M*(1-l/2)) (h1 : (2-l)^2 ≤ 4*M*(1-l)) :
    (2-h)^2 ≤ 4*M*(1-(l+h)/2) := by
  by_cases hl : l=0
  · have hz : h=0 := by grind
    rw [hl,hz]
    rw [hl] at h0
    grind
  · have hlp : 0 < l := by grind
    apply (mul_le_mul_iff_of_pos_left hlp).mp
    have H0 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ l-h by grind)
    have H1 := mul_le_mul_of_nonneg_left h1 hh
    have H2 := mul_nonneg (mul_nonneg (show 0 ≤ l by grind) hh) (show 0 ≤ l-h by grind)
    grind

theorem small_mode_poly {l : R} (h0 : 0 ≤ l) (h1 : l ≤ 2/3) :
    (2-l)^3 ≤ 8*(1-l) := by
  have hn := mul_nonneg h0 (show 0 ≤ 4-6*l+l^2 by have := sq_nonneg (a:=l); grind)
  grind

/-- Squared real-axis endpoint as a manifestly monotone rational expression. -/
theorem axis_square {l : R} (hl : l < 1) :
    (2-l)^2/(4*(1-l)) = 1+l^2/(4*(1-l)) := by
  have hp : 0 < 4*(1-l) := by grind
  apply le_antisymm
  · apply (PPT.Finite.div_le hp).mpr
    have := Field.div_mul_cancel (x:=l^2) (show 4*(1-l)≠0 by grind)
    grind
  · apply (PPT.Finite.le_div hp).mpr
    have := Field.div_mul_cancel (x:=l^2) (show 4*(1-l)≠0 by grind)
    grind

theorem axis_square_mono {l L : R} (h0 : 0 ≤ l) (h1 : l ≤ L) (h2 : L < 1) :
    (2-l)^2/(4*(1-l)) ≤ (2-L)^2/(4*(1-L)) := by
  rw [axis_square (by grind),axis_square h2]
  have h : Bound (l^2) (L^2) := ⟨sq_nonneg,le_sq h0 h1⟩
  have hp : 0 < 4*(1-L) := by grind
  have he := (h.div hp (show 4*(1-L) ≤ 4*(1-l) by grind)).le
  grind

theorem small_mode_endpoints {l : R} (h0 : 0 ≤ l) (h1 : l ≤ 2/3) :
    (2-l)^2/(4*(1-l)) ≤ 1/(1-l/2) := by
  have h := small_mode_poly h0 h1
  have hp : 0 < 4*(1-l) := by grind
  have hq : 0 < 1-l/2 := by grind
  rw [PPT.Finite.div_le hp]
  apply (mul_le_mul_iff_of_pos_right hq).mp
  have he := Field.div_mul_cancel (x:=(1:R)) (show (1-l/2)≠0 by grind)
  have heq : 1/(1-l/2)*(4*(1-l))*(1-l/2) = 4*(1-l) := by grind
  rw [heq]
  have hl : (2-l)^2*(1-l/2)=(2-l)^3/2 := by grind
  rw [hl]
  grind

variable [Roots R]

def axisU (l h : R) : R := (2-h)/(2*root (1-(l+h)/2))
def axisS (l : R) : R := root (1-l/2)
def axisEnd0 (l : R) : R := 1/axisS l
def axisEnd1 (l : R) : R := (2-l)/(2*root (1-l))
def axisEnd (l : R) : R := larger (axisEnd0 l) (axisEnd1 l)

theorem root_pos_of_pos {s : R} (hs : 0 < s) : 0 < root s := by
  have h := sq s (by grind)
  have hn := nn s
  grind

theorem axisU_sq {l h : R} (_h0 : 0 ≤ h) (h1 : h ≤ l) (h2 : l < 1) :
    (axisU l h)^2 = (2-h)^2/(4*(1-(l+h)/2)) := by
  let w := 1-(l+h)/2
  let u := root w
  have hs : u^2=w := sq w (by dsimp [w]; grind)
  change ((2-h)/(2*u))^2 = (2-h)^2/(4*w)
  have hinv := Field.inv_mul (2*u) (2*u)
  have heq : (2*u)*(2*u)=4*w := by grind
  rw [heq] at hinv
  simp only [Field.div_eq_mul_inv]
  grind

theorem axisEnd0_eq (l : R) : axisEnd0 l = axisU l 0 := by
  unfold axisEnd0 axisS axisU
  simp only [Field.div_eq_mul_inv]
  have he := Field.inv_mul (2:R) (root (1-l/2))
  grind

theorem axisEnd1_eq (l : R) : axisEnd1 l = axisU l l := by
  unfold axisEnd1 axisU
  have h : l = (l+l)/2 := by grind
  rw [← h]

theorem axis_modes {l h : R} (h0 : 0 ≤ h) (h1 : h ≤ l) (h2 : l < 1) :
    1 ≤ axisU l h ∧ axisU l h ≤ axisEnd l := by
  have l0 : 0 ≤ l := by grind
  have hp := root_pos_of_pos (show 0 < 1-(l+h)/2 by grind)
  have hq : 0 < 2*root (1-(l+h)/2) := by grind
  have hs := sq (1-(l+h)/2) (by grind)
  have hA : 1 ≤ axisU l h := by
    unfold axisU
    apply (PPT.Finite.le_div hq).mpr
    apply of_sq (show 0 ≤ 2-h by grind)
    have hh := sq_nonneg (a:=h)
    grind
  have hA0 := axisU_sq (l := l) (h := 0) (by grind) l0 h2
  have hA1 := axisU_sq l0 (show l≤l by grind) h2
  rw [← axisEnd0_eq] at hA0
  rw [← axisEnd1_eq] at hA1
  have hA0nn : 0 ≤ axisEnd0 l := nn_div (by grind) (root_pos_of_pos (by grind))
  have hA1nn : 0 ≤ axisEnd1 l := nn_div (by grind)
    (show 0 < 2*root (1-l) by have := root_pos_of_pos (show 0 < 1-l by grind); grind)
  have hM0 : axisEnd0 l ≤ axisEnd l := by unfold axisEnd larger; split <;> grind
  have hM1 : axisEnd1 l ≤ axisEnd l := by unfold axisEnd larger; split <;> grind
  have hU0 := le_sq hA0nn hM0
  have hU1 := le_sq hA1nn hM1
  rw [hA0] at hU0
  rw [hA1] at hU1
  have hden0 : 0 < 4*(1-(l+0)/2) := by grind
  have hden1 : 0 < 4*(1-(l+l)/2) := by grind
  rw [PPT.Finite.div_le hden0] at hU0
  rw [PPT.Finite.div_le hden1] at hU1
  have H0 : (2:R)^2 ≤ 4*(axisEnd l)^2*(1-l/2) := by grind
  have H1 : (2-l)^2 ≤ 4*(axisEnd l)^2*(1-l) := by grind
  have Hd := endpoint_quad h0 h1 H0 H1
  refine ⟨hA, of_sq (by grind) ?_⟩
  rw [axisU_sq h0 h1 h2, PPT.Finite.div_le (show 0 < 4*(1-(l+h)/2) by grind)]
  grind

theorem axisEnd0_sq {l : R} (hl0 : 0 ≤ l) (hl1 : l < 1) :
    (axisEnd0 l)^2=1/(1-l/2) := by
  rw [axisEnd0_eq,axisU_sq (by grind) hl0 hl1]
  have h : (0:R)+l=l := by grind
  have he : (2-(0:R))^2 = 4 := by grind
  have hden : 0 < 1-l/2 := by grind
  rw [he]
  let s := 1-l/2
  have heq : 4*(1-(l+0)/2) = 4*s := by dsimp [s]; grind
  rw [heq]
  change 4/(4*s)=1/s
  simp only [Field.div_eq_mul_inv,Field.inv_mul]
  grind

theorem axisEnd1_sq {l : R} (hl0 : 0 ≤ l) (hl1 : l < 1) :
    (axisEnd1 l)^2=(2-l)^2/(4*(1-l)) := by
  rw [axisEnd1_eq,axisU_sq hl0 (by grind) hl1]
  have h : (l+l)/2=l := by grind
  rw [h]

theorem axisEnd0_nn {l : R} (h : l<1) : 0 ≤ axisEnd0 l := by
  unfold axisEnd0 axisS
  exact nn_div (by grind) (root_pos_of_pos (by grind))

theorem axisEnd1_nn {l : R} (h : l<1) : 0 ≤ axisEnd1 l := by
  unfold axisEnd1
  have := root_pos_of_pos (show 0<1-l by grind)
  exact nn_div (by grind) (by grind)

theorem axisEnd_small {l : R} (h0 : 0 ≤ l) (h1 : l≤2/3) : axisEnd l=axisEnd0 l := by
  have h2 : l<1 := by grind
  have H := small_mode_endpoints h0 h1
  rw [← axisEnd1_sq h0 h2,← axisEnd0_sq h0 h2] at H
  have h := of_sq (axisEnd0_nn h2) H
  unfold axisEnd larger
  split <;> grind

theorem axisEnd_mono {l L : R} (h0 : 0≤l) (h1 : l≤L) (h2 : L<1) :
    axisEnd l ≤ axisEnd L := by
  have h3 : 0≤L := by grind
  have h4 : l<1 := by grind
  have hSq1 := axis_square_mono h0 h1 h2
  rw [← axisEnd1_sq h0 h4,← axisEnd1_sq h3 h2] at hSq1
  have hu1 := of_sq (axisEnd1_nn h2) hSq1
  have hq : (0:R) < 1-L/2 := by grind
  have hs : 1-L/2 ≤ 1-l/2 := by grind
  have hSq0 := ((same (show (0:R)≤1 by grind)).div hq hs).le
  rw [← axisEnd0_sq h0 h4,← axisEnd0_sq h3 h2] at hSq0
  have hu0 := of_sq (axisEnd0_nn h2) hSq0
  unfold axisEnd larger
  split <;> split <;> grind

theorem axisEnd_one {l : R} (h0 : 0≤l) (h1 : l<1) : 1 ≤ axisEnd l := by
  have H := axis_modes (h:=(0:R)) (by grind) h0 h1
  exact le_trans H.1 H.2

def axisSlope (A l : R) : R :=
  (4*axisEnd0 l*(axisEnd0 l+1)-2*A)/(2*axisS l*(1+axisS l))

theorem axisSlope_eq {A l : R} (hl : 0 ≤ l) (hq : l≤2/3) :
    angularCost A (axisEnd l)=l*axisSlope A l := by
  have hpos : 0<1-l/2 := by grind
  have hs := root_pos_of_pos hpos
  have he := sq (1-l/2) (by grind)
  rw [axisEnd_small hl hq]
  unfold angularCost axisSlope axisEnd0 axisS
  let s := root (1-l/2)
  have hs0 : 0 < s := hs
  have hse : s^2=1-l/2 := he
  have hp : 0 < 2*s*(1+s) := by grind
  have h1 : 1/s - 1 = l/(2*s*(1+s)) := by
    have H := Field.div_mul_cancel (x:=(1:R)) (show s≠0 by grind)
    have hFact : (1/s-1)*(2*s*(1+s))=2*((1/s)*s-s)*(1+s) := by grind
    rw [H] at hFact
    have hprod : (1/s-1)*(2*s*(1+s))=l := by grind
    apply le_antisymm
    · exact (PPT.Finite.le_div hp).mpr (by rw [hprod]; grind)
    · exact (PPT.Finite.div_le hp).mpr (by rw [hprod]; grind)
  change (1/s-1)*(4*(1/s)*(1/s+1)-2*A) =
      l*((4*(1/s)*(1/s+1)-2*A)/(2*s*(1+s)))
  rw [h1]
  simp only [Field.div_eq_mul_inv]
  grind

theorem axisSlope_mono {A B l L : R} (hA : A≤4) (hBA : B≤A)
    (h0 : 0≤l) (h1 : l≤L) (h2 : L≤2/3) : Bound (axisSlope A l) (axisSlope B L) := by
  have hl : l≤2/3 := by grind
  have hl1 : l<1 := by grind
  have hL1 : L<1 := by grind
  have hL0 : 0≤L := by grind
  have hu := axisEnd_mono h0 h1 hL1
  rw [axisEnd_small h0 hl,axisEnd_small hL0 h2] at hu
  have hu₀ := axisEnd_one h0 hl1
  rw [axisEnd_small h0 hl] at hu₀
  let u := axisEnd0 l
  let v := axisEnd0 L
  have hu1 : 1≤u := hu₀
  have huv : u≤v := hu
  have h1a := mul_le_mul_of_nonneg_right huv (show 0≤u+1 by grind)
  have h2a := mul_le_mul_of_nonneg_left (show u+1≤v+1 by grind) (show 0≤v by grind)
  have hnn := mul_le_mul_of_nonneg_left hu1 (show 0≤u+1 by grind)
  have hn : Bound (4*u*(u+1)-2*A) (4*v*(v+1)-2*B) := ⟨by grind,by grind⟩
  have hsu : 0<axisS L := root_pos_of_pos (by grind)
  have hs : axisS L ≤ axisS l := root_mono (by grind) (by grind)
  have hc := mul_le_mul_of_nonneg_left (show 1+axisS L≤1+axisS l by grind)
    (show 0≤axisS L by grind)
  have hd := mul_le_mul_of_nonneg_right hs (show 0≤1+axisS l by grind)
  have hp := mul_pos (mul_pos (show (0:R)<2 by grind) hsu)
    (show 0<1+axisS L by grind)
  have hprod := mul_le_mul_of_nonneg_left (le_trans hc hd) (show (0:R)≤2 by grind)
  exact hn.div hp (by grind)

#print axioms axisEnd_small
#print axioms axisEnd_mono
#print axioms axisSlope_eq
#print axioms axisSlope_mono

#print axioms angularCost_mono
#print axioms endpoint_quad
#print axioms small_mode_endpoints
#print axioms axis_square_mono
#print axioms axis_modes
end
end PPT.Five


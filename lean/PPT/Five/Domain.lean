import PPT.Finite.Base

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open PPT.Finite (Roots root_mono le_sq of_sq nn_div mono_div pos_div)
open PPT.Finite.Roots
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
set_option maxHeartbeats 3000000

def surplus5 (b δ : R) : R :=
  (1-2*b)^2*((1-δ/5)^2-1/2)-1/6

theorem surplus5_expand (b δ : R) :
    surplus5 b δ = (1-2*b)^2*(1-δ/5)^2+2*b*(1-b)-2/3 := by
  unfold surplus5
  grind

theorem surplus5_mono {b₀ b δ₀ δ : R}
    (_hb0 : 0 ≤ b₀) (hbb : b₀ ≤ b) (hb : b ≤ 1/4)
    (_hd0 : 0 ≤ δ₀) (hdd : δ₀ ≤ δ) (hd : δ ≤ 1) :
    surplus5 b δ ≤ surplus5 b₀ δ₀ := by
  have hβ₁ : 0 ≤ 1-2*b := by grind
  have hβ₂ : (1-2*b)^2 ≤ (1-2*b₀)^2 := le_sq hβ₁ (by grind)
  have fractions := mono_div hdd (show (0:R)<5 by grind)
  have hδ₁ : 4/5 ≤ 1-δ/5 := by grind
  have hδ₂ : (1-δ/5)^2 ≤ (1-δ₀/5)^2 := le_sq (by grind) (by grind)
  have hδ₃ : (4/5:R)^2 ≤ (1-δ/5)^2 := le_sq (by grind) hδ₁
  have hδ₄ : 0 ≤ (1-δ/5)^2-1/2 := by grind
  have hA := mul_le_mul_of_nonneg_right hβ₂ hδ₄
  have hB := mul_le_mul_of_nonneg_left
    (show (1-δ/5)^2-1/2 ≤ (1-δ₀/5)^2-1/2 by grind) (sq_nonneg (a := 1-2*b₀))
  unfold surplus5
  grind

theorem beta_bound {b : R} (hb0 : 0 ≤ b)
    (hh : (2:R)/3 ≤ 1-b) (hm : (2:R)/3 ≤ (1-b)^2+b^2) :
    b ≤ 1/4 := by
  have := mul_le_mul_of_nonneg_right hh hb0
  grind

theorem delta_bound {b δ : R} (hb0 : 0 ≤ b) (hb1 : b ≤ 1/4)
    (hd : δ ≤ 5) (hf : 0 ≤ surplus5 b δ) :
    δ ≤ 14/15 := by
  have hβ : 0 < (1-2*b)^2 := by
    have := mul_pos (show 0 < 1-2*b by grind) (show 0 < 1-2*b by grind)
    grind
  have hprod := mul_nonneg (show 0 ≤ (2:R)/3*b by grind) (show 0 ≤ 1-b by grind)
  rw [surplus5_expand] at hf
  have hmul : 0 ≤ (1-2*b)^2 * ((1-δ/5)^2-2/3) := by grind
  have hnum : 0 ≤ (1-δ/5)^2-2/3 := by
    apply Classical.byContradiction
    intro hn
    have := mul_neg_of_pos_of_neg hβ (show (1-δ/5)^2-2/3 < 0 by grind)
    grind
  apply Classical.byContradiction
  intro hc
  have hx : 0 ≤ 1-δ/5 := by grind
  have hy : 1-δ/5 ≤ 61/75 := by grind
  have hsq := le_sq hx hy
  grind

variable [Roots R]

def boundTrace5 (f : R) :=
  25*f/(2/3+root ((2/3)^2+25*f/15))

theorem trace_bound5 {t f : R} (ht : 0 ≤ t) (hf : 0 ≤ f)
    (H : (4/3)*t+t^2/15 ≤ 25*f) : t ≤ boundTrace5 f := by
  let r := root (((2/3:R)^2)+25*f/15)
  have hr0 : 0 ≤ r := nn _
  have hr2 : r^2=(2/3:R)^2+25*f/15 := sq _ (by grind)
  have hr : t/15+2/3 ≤ r := by
    apply of_sq hr0
    rw [hr2]
    grind
  have hl := mul_le_mul_of_nonneg_right hr (show 0 ≤ 15*(r+2/3) by grind)
  unfold boundTrace5
  have hden : 0 < r+2/3 := by grind
  change t ≤ 25*f/(2/3+r)
  apply (PPT.Finite.le_div (show 0 < (2/3:R)+r by grind)).mpr
  grind

theorem large_v_no (β δ x t : R) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1/4)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 14/15)
    (hx : 2+root (1-δ) ≤ x)
    (ht : (1-β)*x^2 ≤ t)
    (H : (4/3)*t+t^2/15 ≤ 25*surplus5 β δ) : False := by
  have hb : (3:R)/4 ≤ 1-β := by grind
  have hre := nn (1-δ)
  have hx0 : 0 ≤ x := by grind
  have ht0 : 0 ≤ t :=
    le_trans (mul_nonneg (by grind) sq_nonneg) ht
  have htx := mul_le_mul_of_nonneg_right hb (sq_nonneg (a:=x))
  by_cases hd : δ ≤ 1/2
  · have H0 := surplus5_mono (b:=β) (δ:=δ) (b₀ := (0:R)) (δ₀ := 0)
      (by grind) hβ0 hβ1 (by grind) hδ0 (by grind)
    have H1 : surplus5 (0:R) 0 = 1/3 := by unfold surplus5; grind
    rw [H1] at H0
    have Hr : (7/10:R) ≤ root (1-δ) := by
      apply of_sq (nn _)
      rw [sq _ (by grind)]
      grind
    have hx2 := le_sq (show (0:R) ≤ 27/10 by grind) (show (27/10:R) ≤ x by grind)
    have hx3 := mul_le_mul_of_nonneg_left hx2 (show (0:R) ≤ 3/4 by grind)
    have ht5 : 5 ≤ t := by grind
    have hts := le_sq (by grind) ht5
    grind
  · have H0 := surplus5_mono (b:=β) (δ:=δ) (b₀ := (0:R)) (δ₀ := 1/2)
      (by grind) hβ0 hβ1 (by grind) (by grind) (by grind)
    have H1 : surplus5 (0:R) (1/2) = 43/300 := by unfold surplus5; grind
    rw [H1] at H0
    have hx2 := le_sq (show (0:R) ≤ 2 by grind) (show (2:R) ≤ x by grind)
    have hx3 := mul_le_mul_of_nonneg_left hx2 (show (0:R) ≤ 3/4 by grind)
    have := sq_nonneg (a:=t)
    grind

omit [Roots R] in
theorem r_cutoff5 (β δ r t : R) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1/4)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 14/15)
    (hr : r^2 ≤ δ/10) (ht : (1-β)*25*r^2 ≤ t)
    (H : (4/3)*t+t^2/15 ≤ 25*surplus5 β δ) : r < 3/10 := by
  by_cases hd : δ < 9/10
  · apply Classical.byContradiction
    intro hn
    have hh := le_sq (show (0:R) ≤ 3/10 by grind) (show (3/10:R) ≤ r by grind)
    grind
  · have H0 := surplus5_mono (b:=β) (δ:=δ) (b₀ := (0:R)) (δ₀ := 9/10)
      (by grind) hβ0 hβ1 (by grind) (by grind) (by grind)
    have H1 : surplus5 (0:R) (9/10) = 43/7500 := by unfold surplus5; grind
    rw [H1] at H0
    have Ht := mul_le_mul_of_nonneg_right (show (3/4:R) ≤ 1-β by grind)
      (mul_nonneg (show (0:R) ≤ 25 by grind) (sq_nonneg (a:=r)))
    have := sq_nonneg (a:=t)
    apply Classical.byContradiction
    intro hn
    have hh := le_sq (show (0:R) ≤ 3/10 by grind) (show (3/10:R) ≤ r by grind)
    grind

#print axioms surplus5_mono
#print axioms beta_bound
#print axioms delta_bound
#print axioms trace_bound5
#print axioms large_v_no
#print axioms r_cutoff5
end
end PPT.Five


import PPT.Finite.Cover

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Nonnegative square roots on the nonnegative cone. -/
class Roots (R : Type u) [Field R] [LE R] where
  root : R → R
  nn : ∀ x, 0 ≤ root x
  sq : ∀ x, 0 ≤ x → (root x)^2 = x

open Roots

def ev (q : Rat) : R := Field.NormNum.ofRat q

theorem ev_add (q r : Rat) : (ev (q+r) : R) = ev q + ev r := Field.NormNum.ofRat_add q r
theorem ev_sub (q r : Rat) : (ev (q-r) : R) = ev q - ev r := Field.NormNum.ofRat_sub q r
theorem ev_mul (q r : Rat) : (ev (q*r) : R) = ev q * ev r := Field.NormNum.ofRat_mul q r
theorem ev_div (q r : Rat) : (ev (q/r) : R) = ev q / ev r := Field.NormNum.ofRat_div q r
theorem ev_pow (q : Rat) (n : Nat) : (ev (q^n) : R) = ev q ^ n := Field.NormNum.ofRat_npow q n
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev_nat (n : Nat) : (ev n : R) = n := (Field.NormNum.natCast_eq n).symm
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev_lit (n : Nat) : (ev (OfNat.ofNat n) : R) = OfNat.ofNat n :=
  (Field.NormNum.ofNat_eq n).symm

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev0 : (ev 0 : R) = 0 := ev_lit 0
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev1 : (ev 1 : R) = 1 := ev_lit 1
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev2 : (ev 2 : R) = 2 := ev_lit 2
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev3 : (ev 3 : R) = 3 := ev_lit 3
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev4 : (ev 4 : R) = 4 := ev_lit 4
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev5 : (ev 5 : R) = 5 := ev_lit 5
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev7 : (ev 7 : R) = 7 := ev_lit 7
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev8 : (ev 8 : R) = 8 := ev_lit 8
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev10 : (ev 10 : R) = 10 := ev_lit 10
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev11 : (ev 11 : R) = 11 := ev_lit 11
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev14 : (ev 14 : R) = 14 := ev_lit 14
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev16 : (ev 16 : R) = 16 := ev_lit 16
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev32 : (ev 32 : R) = 32 := ev_lit 32
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev73 : (ev 73 : R) = 73 := ev_lit 73
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev87 : (ev 87 : R) = 87 := ev_lit 87
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev100 : (ev 100 : R) = 100 := ev_lit 100
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev204 : (ev 204 : R) = 204 := ev_lit 204
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev368 : (ev 368 : R) = 368 := ev_lit 368
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev739 : (ev 739 : R) = 739 := ev_lit 739
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ev1000 : (ev 1000 : R) = 1000 := ev_lit 1000
theorem ev_pos {q : Rat} (h : 0 < q) : 0 < (ev q : R) := by
  have hn := Rat.num_nonneg.mpr (show 0 ≤ q by grind)
  have hh : q.num ≠ 0 := fun h' => (show q ≠ 0 by grind) (Rat.num_eq_zero.mp h')
  have hp : (0 : R) < q.num := pos_intCast_of_pos _ (by omega)
  have hd : (0 : R) < q.den := pos_natCast_of_pos _ q.den_pos
  unfold ev Field.NormNum.ofRat
  rw [Field.div_eq_mul_inv]
  exact mul_pos hp (inv_pos_iff.mpr hd)

theorem ev_lt {q r : Rat} (h : q < r) : (ev q : R) < ev r := by
  have hh := ev_pos (R := R) ((Rat.lt_iff_sub_pos q r).mp h)
  rw [ev_sub] at hh
  grind

theorem ev_le {q r : Rat} (h : q ≤ r) : (ev q : R) ≤ ev r := by
  by_cases e : q = r
  · rw [e]; grind
  have := ev_lt (R := R) (show q < r by grind)
  grind

theorem ev_nonneg {q : Rat} (h : 0 ≤ q) : (0:R) ≤ ev q := by
  have := ev_le (R := R) h
  rw [ev_lit] at this
  exact this

theorem of_ev_nn {q : Rat} (h : (0:R) ≤ ev q) : 0 ≤ q := by
  apply Classical.byContradiction
  intro hn
  have := ev_lt (R := R) (show q < 0 by grind)
  rw [ev_lit] at this
  grind

def smaller (a b : R) : R := by classical exact if a ≤ b then a else b
def larger (a b : R) : R := by classical exact if a ≤ b then b else a

theorem ev_min (q r : Rat) : (ev (min q r) : R) = smaller (ev q) (ev r) := by
  rw [Rat.min_def]; unfold smaller
  by_cases h : q ≤ r
  · have := ev_le (R := R) h; grind
  · have := ev_lt (R := R) (show r < q by grind); grind

theorem ev_max (q r : Rat) : (ev (max q r) : R) = larger (ev q) (ev r) := by
  rw [Rat.max_def]; unfold larger
  by_cases h : q ≤ r
  · have := ev_le (R := R) h; grind
  · have := ev_lt (R := R) (show r < q by grind); grind

variable {a b c d : R}

theorem le_div (hc : 0 < c) : a ≤ b/c ↔ a*c ≤ b := by
  rw [Field.div_eq_mul_inv, le_mul_inv_iff_mul_le _ _ hc]

theorem div_le (hb : 0 < b) : a/b ≤ c ↔ a ≤ c*b := by
  rw [← mul_le_mul_iff_of_pos_right hb, Field.div_mul_cancel (show b ≠ 0 by grind)]

theorem pos_div (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  rw [Field.div_eq_mul_inv]
  exact mul_pos ha (inv_pos_iff.mpr hb)

theorem nn_div (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a/b := by
  rw [le_div hb]; grind

theorem mono_div (hac : a ≤ c) (hb : 0 < b) : a/b ≤ c/b := by
  rw [div_le hb, Field.div_mul_cancel (show b ≠ 0 by grind)]
  exact hac

theorem le_sq (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  have := mul_le_mul_of_nonneg_left hab ha
  have := mul_le_mul_of_nonneg_right hab (show 0 ≤ b by grind)
  grind

theorem of_sq (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
  grind

structure Bound (a b : R) : Prop where
  nn : 0 ≤ a
  le : a ≤ b

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem Bound.hi (h : Bound a b) : 0 ≤ b := le_trans h.nn h.le
theorem same (h : 0 ≤ a) : Bound a a := ⟨h,by grind⟩
omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem Bound.relax (h : Bound a b) (k : b ≤ c) : Bound a c := ⟨h.nn,le_trans h.le k⟩
theorem Bound.add (h : Bound a b) (k : Bound c d) : Bound (a+c) (b+d) :=
  ⟨by have := h.nn; have := k.nn; grind,by have := h.le; have := k.le; grind⟩
theorem Bound.mul (h : Bound a b) (k : Bound c d) : Bound (a*c) (b*d) :=
  ⟨mul_nonneg h.nn k.nn,le_trans (mul_le_mul_of_nonneg_right h.le k.nn)
    (mul_le_mul_of_nonneg_left k.le h.hi)⟩
theorem Bound.sq (h : Bound a b) : Bound (a^2) (b^2) := ⟨sq_nonneg,le_sq h.nn h.le⟩
theorem Bound.div (h : Bound a b) (hp : 0 < d) (k : d ≤ c) : Bound (a/c) (b/d) := by
  have hc : 0 < c := by grind
  refine ⟨nn_div h.nn hc,?_⟩
  apply (le_div hp).mpr
  have := mul_le_mul_of_nonneg_left k (nn_div h.nn hc)
  rw [Field.div_mul_cancel (show c ≠ 0 by grind)] at this
  exact le_trans this h.le
theorem Bound.scale (h : Bound a b) (hc : 0 < c) : Bound (a/c) (b/c) := h.div hc (by grind)
theorem Bound.min (h : Bound a b) (k : Bound c d) : Bound (smaller a c) (smaller b d) := by
  unfold smaller; obtain ⟨_,_⟩ := h; obtain ⟨_,_⟩ := k; constructor <;> grind
theorem Bound.max (h : Bound a b) (k : Bound c d) : Bound (larger a c) (larger b d) := by
  unfold larger; obtain ⟨_,_⟩ := h; obtain ⟨_,_⟩ := k; constructor <;> grind

variable [Roots R]
theorem root_mono (ha : 0 ≤ a) (hab : a ≤ b) : root a ≤ root b := by
  apply of_sq (nn b)
  rw [sq _ ha, sq _ (le_trans ha hab)]
  exact hab

theorem hi_bound {q : Rat} (h : Bound a (ev q)) : Bound (root a) (ev (hi q)) := by
  have hq := of_ev_nn h.hi
  have hu := ev_lt (R := R) (root_enclosure q hq).2.2
  rw [ev_mul] at hu
  have hh : 0 ≤ hi q := by
    unfold hi; rw [← Rat.divInt_ofNat,
      Rat.divInt_nonneg_iff_of_pos_right (Int.natCast_pos.mpr (show 0 < scale by decide))]
    exact Int.natCast_nonneg _
  refine ⟨nn a, of_sq (ev_nonneg hh) ?_⟩
  rw [sq _ h.nn]
  have := h.le
  grind

theorem lo_bound {q : Rat} (hq : 0 ≤ q) (h : ev q ≤ a) : Bound (ev (lo q)) (root a) := by
  obtain ⟨h0,h1,_⟩ := root_enclosure q hq
  have hu := ev_le (R := R) h1
  rw [ev_mul] at hu
  refine ⟨ev_nonneg h0, of_sq (nn a) ?_⟩
  rw [sq _ (le_trans (ev_nonneg hq) h)]
  grind

end
end PPT.Finite

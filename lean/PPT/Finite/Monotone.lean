import PPT.Finite.Controls

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev8 ev10 ev11 ev14 ev16 ev32 ev73 ev87 ev100 ev204 ev368 ev739 ev1000

theorem lo_positive {q : Rat} (h : 1/4 ≤ q) : 0 < lo q := by
  obtain ⟨hl,_,hh⟩ := root_enclosure q (by grind)
  have he : hi q = lo q + 1/100000000 := by
    unfold lo hi
    rw [Rat.mkRat_eq_div,Rat.mkRat_eq_div,Int.natCast_add,Int.natCast_one,
        Rat.intCast_add,Rat.intCast_one]
    have hn : (scale:Rat) = 100000000 := by decide
    rw [hn]; grind
  apply Classical.byContradiction
  intro hn
  have hh' : hi q = 1/100000000 := by grind
  rw [hh'] at hh
  grind

/-- Monotonicity of the Padé coordinates used in the harmonic bound. -/
def skew (t : R) := (1-t)/(1+t)
theorem skew_bounds {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Bound (skew b) (skew a) ∧ skew a ≤ 1 := by
  unfold skew
  refine ⟨(Bound.div ⟨by grind,by grind⟩ (by grind) (by grind)),?_⟩
  rw [div_le (by grind)]
  grind

theorem lowerMoment {a b t u : R} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (htu : t ≤ u) : Bound (moment b u) (moment a t) := by
  have ha' := mul_pos (show 0 < 2*a by grind) ht
  have hb' := mul_pos (show 0 < 2*b by grind) (show 0 < u by grind)
  unfold moment
  refine ⟨nn_div (by grind) hb',?_⟩
  rw [div_le hb', Field.div_mul, le_div ha']
  have := mul_le_mul_of_nonneg_right hab (show 0 ≤ t by grind)
  have := mul_le_mul_of_nonneg_left htu (show 0 ≤ b by grind)
  have := mul_le_mul_of_nonneg_left htu (mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ b by grind))
  grind

theorem betaGain {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Bound (2*a-a*a) (2*b-b*b) := by
  have := mul_nonneg ha (show 0 ≤ 2-a by grind)
  have := mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ 2-a-b by grind)
  constructor <;> grind

def damping (A z : R) := 1-A/4*(1-z)^2/(1+z)
theorem damping_mono {A A' z z' : R} (hA : Bound A A') (hA' : A' ≤ 4)
    (hz : Bound z z') (hz' : z' ≤ 1) :
    Bound (damping A' z) (damping A z') := by
  have hz0 := hz.nn
  have hz1 := hz.le
  have hA0 := hA.hi
  have he : Bound (1-z') (1-z) := ⟨by grind,by grind⟩
  have hh := ((hA.scale (show 0 < (4:R) by grind)).mul he.sq).div
    (show 0 < 1+z by grind) (show 1+z ≤ 1+z' by grind)
  have h1 : Bound (A'/4) 1 := by
    constructor
    · exact nn_div hA0 (by grind)
    · rw [div_le (by grind)]; grind
  have h2 := h1.mul ((same he.hi).relax (show 1-z ≤ 1 by grind)).sq
  have h3 := h2.div (show 0 < (1:R) by grind) (show 1 ≤ 1+z by grind)
  have := hh.le; have := h3.le
  unfold damping
  constructor <;> grind

def weight (D b : R) := smaller 4 (8*(1-b/2)*(1-b/2)*D/(D+2)-2)

theorem weight_mono {D b b' : R} (hD : 6 ≤ D) (hb : b ≤ b') (hb' : b' ≤ 1/5) :
    Bound (weight D b') (weight D b) ∧ weight D b ≤ 4 := by
  have hu : Bound (1-b'/2) (1-b/2) := ⟨by grind,by grind⟩
  have he := ((same (show (0:R) ≤ 8 by grind)).mul hu |>.mul hu |>.mul
    (same (show 0 ≤ D by grind))).scale (show 0 < D+2 by grind)
  have hx : 2 ≤ 8*(1-b'/2)*(1-b'/2)*D/(D+2) := by
    rw [le_div (by grind)]
    have hh := le_sq (show 0 ≤ (9:R)/10 by grind) (show 9/10 ≤ 1-b'/2 by grind)
    have := mul_le_mul_of_nonneg_right hh (show 0 ≤ D by grind)
    grind
  have hh := he.le
  have hl (a : R) : smaller 4 a ≤ 4 := by unfold smaller; grind
  unfold weight
  exact ⟨(same (show (0:R) ≤ 4 by grind)).min ⟨by grind,by grind⟩,hl _⟩

variable [Roots R]
open Roots
variable {d v : Nat} {b : Box} {s : Controls R d v}

theorem Local.parameter (h : Local s b) : Bound s.δ (ev b.q) :=
  ⟨s.delta.1,h.delta.2.2.1⟩

theorem Local.moment (h : Local s b) (ht : 0 < tQ b) :
    Bound (PPT.Finite.moment (1-s.δ) (root (1-s.δ))) (ev (MQ b)) := by
  obtain ⟨_,_,hq,h1⟩ := h.delta
  have he := lowerMoment (show 0 < (1:R)-ev b.q by grind) (show 1-ev b.q ≤ 1-s.δ by grind)
    (ev_pos ht) h.lowRoot.le
  simpa [MQ,PPT.Finite.moment] using he

theorem Local.root_le (h : Local s b) : root (1-s.δ) ≤ 1 := by
  have := h.parameter.nn; have := h.parameter.le; have := h.delta.2.2.2
  apply of_sq (by grind)
  rw [sq _ (by grind)]
  grind

end
end PPT.Finite

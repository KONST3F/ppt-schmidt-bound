import PPT.Finite.Head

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

def pressure (D v β : R) :=
  let j := D*D+v*v
  let u := 1-β/2
  (4*u*u*j*j/(j+2*D)-2*j)/D^2

def saving (D β t : R) := (2*β-β*β)*(1-skew t/D)^2
def tail (β M : R) := 739/100*β*β*M

def weightQ (d : Nat) (b : Box) :=
  min 4 (8*(1-b.b1/2)*(1-b.b1/2)*(d:Rat)/(d+2)-2)

theorem pressure_mono {D v a b : R} (hD : 0 < D) (hab : a ≤ b) (hb : b ≤ 1/5) :
    pressure D v b ≤ pressure D v a := by
  let j := D*D+v*v
  have hj : 0 ≤ j := by unfold j; have := sq_nonneg (a := D); have := sq_nonneg (a := v); grind
  have hu : Bound (1-b/2) (1-a/2) := ⟨by grind,by grind⟩
  have ht := (((((same (show (0:R) ≤ 4 by grind)).mul hu).mul hu).mul
    (same hj)).mul (same hj)).scale (show 0 < j+2*D by grind)
  apply mono_div _ (sq_pos (show D ≠ 0 by grind))
  have := ht.le
  unfold j at this
  grind

theorem saving_mono {D a b t u : R} (hD : 6 ≤ D) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1/5) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1) :
    saving D a t ≤ saving D b u := by
  obtain ⟨hs,hs1⟩ := skew_bounds ht htu hu
  have hl := (hs.scale (show 0 < D by grind)).le
  have hh : skew t/D ≤ 1 := by rw [div_le (by grind)]; grind
  have he : Bound (1-skew t/D) (1-skew u/D) := ⟨by grind,by grind⟩
  exact ((betaGain ha hab (by grind)).mul he.sq).le

variable [Roots R]
open Roots
variable {d v : Nat} {b : Box} {s : Controls R d v}

/-- Pressure after subtracting the first and last blocks. -/
def room (s : Controls R d v) : R :=
  let M := moment (1-s.δ) (root (1-s.δ))
  pressure (d:R) v s.β + saving (d:R) s.β (root (1-s.δ))
    - rawHead (d:R) (count d v) s.δ M * damping (weight (d:R) s.β) (harmonic (1-s.δ))
    - tail s.β M

theorem budget_identity (d v : Nat) (b : Box) :
    budgetQ d v b = pressure (d:Rat) v b.b1 + saving (d:Rat) b.b0 (tQ b)
      - rawQ d v b * damping (weightQ d b) (harmonicQ b)
      - tail b.b1 (MQ b) := by rfl

theorem Local.room_lower (h : Local s b) (ht : 0 < tQ b) : ev (budgetQ d v b) ≤ room s := by
  obtain ⟨h0,h1,h2,h3⟩ := h.beta
  have hD := six (R := R) h.dim
  have hp := pressure_mono (v := (v:R)) (show (0:R) < d by grind) h2 h3
  have hg := saving_mono hD h0 h1 (le_trans h2 h3) h.lowRoot.nn h.lowRoot.le h.root_le
  obtain ⟨hw,hw'⟩ := weight_mono hD h2 h3
  obtain ⟨hz,hz'⟩ := h.harmonic
  have hhead := ((h.raw ht).mul (damping_mono hw hw' hz hz')).le
  have hb : Bound s.β (ev b.b1) := ⟨s.beta.1,h2⟩
  have htail := ((((same (show (0:R) ≤ 739/100 by grind)).mul hb).mul hb).mul (h.moment ht)).le
  have hp' : ev (pressure (d:Rat) v b.b1) ≤ pressure (d:R) v s.β := by simpa [pressure] using hp
  have hg' : ev (saving (d:Rat) b.b0 (tQ b)) ≤ saving (d:R) s.β (root (1-s.δ)) := by
    simpa [saving,skew] using hg
  have hwq : (ev (weightQ d b) : R) = weight (d:R) (ev b.b1) := by simp [weight,weightQ]
  have hDamp : (ev (damping (weightQ d b) (harmonicQ b)) : R) =
      damping (weight (d:R) (ev b.b1)) (ev (harmonicQ b)) := by simp [damping,hwq]
  rw [budget_identity,ev_sub,ev_sub,ev_add,ev_mul,hDamp]
  unfold room
  simp only [tail,ev_mul,ev_div,ev739,ev100]
  grind

end
end PPT.Finite

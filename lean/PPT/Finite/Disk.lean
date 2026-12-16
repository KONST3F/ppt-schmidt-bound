import PPT.Finite.Pressure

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

def phase (a U : R) := (2+U-2*a)/(2+U+2*a)
def gap (a U : R) := 1-U/(2+U+2*a)

def cap (a U B : R) (limit : Option R) :=
  match limit with
  | none => phase a U
  | some l => smaller (phase a U) (B*l+U*U/16)

def allowance (D δ β a ρ w B U z : R) :=
  2*((73/10+87/10*z)/(1-z)*((B*(δ+D*ρ)+D*U*ρ/16)/gap a U)^2)*(β*ρ+w)

def UQ (ρ off : Rat) := (hi (ρ+off*off)+off)^2
def phaseQ (a U : Rat) (limit : Option Rat) :=
  match limit with
  | none => phase a U
  | some l => min (phase a U) (diskB a*l+U*U/16)

theorem chart_mono {a U V : R} (ha : 0 < a) (ha' : a ≤ 7/10) (hu : Bound U V) :
    Bound (phase a U) (phase a V) ∧ gap a V ≤ gap a U := by
  obtain ⟨hl,hh⟩ := hu
  have hd : 0 < 2+U+2*a := by grind
  have hd' : 0 < 2+V+2*a := by grind
  unfold phase gap
  have he := mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ V-U by grind)
  have he' : U/(2+U+2*a) ≤ V/(2+V+2*a) := by
    rw [div_le hd,Field.div_mul,le_div hd']
    grind
  refine ⟨⟨nn_div (by grind) hd,?_⟩,by grind⟩
  rw [div_le hd,Field.div_mul,le_div hd']
  grind

theorem allowance_mono {D δ q β β' a ρ w w' B B' U U' z z' : R}
    (hD : 0 ≤ D) (hδ : Bound δ q) (hβ : Bound β β') (hρ : 0 < ρ)
    (hw : Bound w w') (hB : Bound B B') (hU : Bound U U') (hz : Bound z z')
    (hz' : z' < 1) (hg : 0 < gap a U') (hgg : gap a U' ≤ gap a U) :
    Bound (allowance D δ β a ρ w B U z) (allowance D q β' a ρ w' B' U' z') := by
  have hr := same (show 0 ≤ ρ by grind)
  have hsc := ((same (show (0:R) ≤ 73/10 by grind)).add
    ((same (show (0:R) ≤ 87/10 by grind)).mul hz)).div
      (show 0 < 1-z' by grind) (show 1-z' ≤ 1-z by have := hz.le; grind)
  have h1 := hB.mul (hδ.add ((same hD).mul hr))
  have h2 := (((same hD).mul hU).mul hr).scale (show (0:R) < 16 by grind)
  have h3 := ((h1.add h2).div hg hgg).sq
  exact ((same (by grind)).mul (hsc.mul h3)).mul ((hβ.mul hr).add hw)

variable [Roots R]
open Roots
def coef (a : R) := larger (204/1000) (1/(4*a*(1+root ((1-a)/2))^2))
def outerRadius (ρ off : R) := (root (ρ+off*off)+off)^2

/-- Right side of the squared mixed estimate, multiplied by (dρ)². -/
def diskCost (D δ β a ρ off w : R) (limit : Option R) :=
  let U := outerRadius ρ off
  allowance D δ β a ρ w (coef a) U (cap a U (coef a) limit)

theorem coefficient {a : Rat} (ha : 0 < a) (ha' : a ≤ 7/10) :
    Bound (coef (ev a:R)) (ev (diskB a)) := by
  have h0 := ev_pos (R := R) ha
  have ht := lo_bound (R := R) (show 0 ≤ (1-a)/2 by grind)
    (show ev ((1-a)/2) ≤ (1-(ev a:R))/2 by simp)
  have hh := (same (show (0:R) ≤ 1 by grind)).add ht
  have hp := mul_pos (show (0:R) < 4*ev a by grind)
    (sq_pos (show (1:R)+ev (lo ((1-a)/2)) ≠ 0 by have := ht.nn; grind))
  have he := (same (show 0 ≤ 4*(ev a:R) by grind)).mul hh.sq
  simp [coef,diskB]
  exact (same (by grind)).max ((same (by grind)).div hp he.le)

theorem enclosingRadius {ρ off : Rat} {o : R} (hρ : 0 < ρ) (ho : Bound o (ev off)) :
    Bound (outerRadius (ev ρ) o) (ev (UQ ρ off)) := by
  have hp := ev_pos (R := R) hρ
  have he : Bound (ev ρ+o*o) (ev (ρ+off*off)) := by
    simp
    exact (same (by grind)).add (ho.mul ho)
  simp [outerRadius,UQ]
  exact ((hi_bound he).add ho).sq

theorem disk_contradiction {D q β r a ρ off w : Rat} {limit : Option Rat}
    {δ β₀ rm o w₀ : R}
    (hD : 0 ≤ (ev D:R)) (hδ : Bound δ (ev q)) (hb : Bound β₀ (ev β))
    (hr : ev r ≤ rm) (ho : Bound o (ev off)) (hw : Bound w₀ (ev w))
    (hlim : ∀ l, limit = some l → 0 ≤ l)
    (hc : disk D q β r a ρ off w limit = true)
    (hs : 0 < (ev a:R) → (ev a:R) ≤ 7/10 → 0 < (ev ρ:R) →
      rm*(ev D*ev ρ)^2 ≤ diskCost (ev D) δ β₀ (ev a) (ev ρ) o w₀ (limit.map ev)) : False := by
  let V := UQ ρ off
  let z' := phaseQ a V limit
  have ht : 0 < ρ ∧ 0 < a ∧ a ≤ 7/10 ∧ 0 ≤ z' ∧ z' < 1 ∧ 0 < gap a V ∧
      allowance D q β a ρ w (diskB a) V z' < r*(D*ρ)^2 := by
    cases limit <;> exact of_decide_eq_true hc
  obtain ⟨hρ,ha,ha',_,hz',hg,hlt⟩ := ht
  have hρ' := ev_pos (R := R) hρ
  have ha0 := ev_pos (R := R) ha
  have ha1 : (ev a:R) ≤ 7/10 := by simpa using ev_le (R := R) ha'
  have hB := coefficient (R := R) ha ha'
  have hV := enclosingRadius hρ ho
  obtain ⟨hm,hgg⟩ := chart_mono ha0 ha1 hV
  let U := outerRadius (ev ρ) o
  have hz : Bound (cap (ev a) U (coef (ev a)) (limit.map ev)) (ev z') := by
    unfold z'
    cases limit with
    | none => simpa [cap,phaseQ,phase,U,V] using hm
    | some l =>
      have hl := ev_nonneg (R := R) (hlim l rfl)
      have hh := hm.min ((hB.mul (same hl)).add ((hV.mul hV).scale (show (0:R) < 16 by grind)))
      simpa [cap,phaseQ,phase,U,V] using hh
  have hz1 : (ev z':R) < 1 := by simpa using ev_lt (R := R) hz'
  have hg1 : 0 < gap (ev a:R) (ev V) := by simpa [gap] using ev_pos (R := R) hg
  have he := allowance_mono hD hδ hb hρ' hw hB hV hz hz1 hg1 hgg
  have hem : (ev (allowance D q β a ρ w (diskB a) V z'):R) =
      allowance (ev D) (ev q) (ev β) (ev a) (ev ρ) (ev w) (ev (diskB a)) (ev V) (ev z') := by
    simp [allowance,gap]
  have hlast := ev_lt (R := R) hlt
  rw [hem,ev_mul,ev_pow,ev_mul] at hlast
  have hn := mul_le_mul_of_nonneg_right hr (sq_nonneg (a := (ev D:R)*ev ρ))
  have hfinal := lt_of_le_of_lt (le_trans (hs ha0 ha1 hρ') he.le) (lt_of_lt_of_le hlast hn)
  exact (show ¬rm*(ev D*ev ρ)^2 < rm*(ev D*ev ρ)^2 by grind) hfinal

end
end PPT.Finite

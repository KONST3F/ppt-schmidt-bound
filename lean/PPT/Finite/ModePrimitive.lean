import PPT.Finite.ModeWeights

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Bounding a single primitive vector

The segment input is a scalar mean-value estimate for a primitive:
multiply its modulus by j+2 and by a real part of 1+tq on the segment.
No band length or geometric-series constant occurs in that input.
-/
namespace Phase
open PPT.Analytic Geometry
open Roots (root)

/-- v = |q|², x = Re q. The boundary phase may be included in p. -/
def Segment (v x : R) (p : Nat → C R) : Prop :=
  ∀ j : Nat, ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧
    ((j:R)+2)^2*(1+t*x)^2*norm (p j) ≤ 4*v^(j+2)

theorem primitive_step {v x z g : R} {p : Nat → C R}
    (hseg : Segment v x p) (h0 : 0 ≤ v) (hv : v ≤ z)
    (hg : 0 < g) (hg' : g ≤ 1) (hx : g ≤ 1+x) (j : Nat) :
    g^2*(modeWeight R j*norm (p j)) ≤ v^2*(multiplier R j*z^j) := by
  obtain ⟨t,ht,ht',hp⟩ := hseg j
  have htx : g ≤ 1+t*x := by
    have := mul_le_mul_of_nonneg_left hx ht
    have := mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ 1-g by grind)
    grind
  have hh := le_sq (show 0 ≤ g by grind) htx
  let k := (j:R)+2
  have hk : 0 < k := by unfold k; have := natCast_nonneg (R := R) (a := j); grind
  have hk' : 0 < k^2 := by rw [Semiring.pow_two]; exact mul_pos hk hk
  have hgap := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (norm_nn (p j))) (show 0 ≤ k^2 by grind)
  have he : k^2*g^2*norm (p j) ≤ 4*v^(j+2) := by
    change k^2*(1+t*x)^2*norm (p j) ≤ _ at hp
    grind
  rw [Semiring.pow_add] at he
  have hw := mul_le_mul_of_nonneg_left he (mode_nonnegative j)
  have hj := mode_power h0 hv j
  have ha := mul_le_mul_of_nonneg_right (first_multiplier (R := R) j).2
    (mul_nonneg hj.1 (sq_nonneg (a := v)))
  have hb := mul_le_mul_of_nonneg_left hj.2
    (mul_nonneg (mul_nonneg (first_multiplier (R := R) j).1
      (show 0 ≤ k^2 by grind)) (sq_nonneg (a := v)))
  rw [← mul_le_mul_iff_of_pos_left hk']
  change 4*modeWeight R j*(v^j*v^2) ≤ multiplier R j*k^2*(v^j*v^2) at ha
  grind

theorem primitive_band {v x z g : R} {p : Nat → C R}
    (hseg : Segment v x p) (h0 : 0 ≤ v) (hv : v ≤ z) (hz : z < 1)
    (hg : 0 < g) (hg' : g ≤ 1) (hx : g ≤ 1+x) (N : Nat) :
    g^2 * band N p ≤ v^2*primitiveFactor z := by
  have h := PPT.Analytic.total_mono (List.range N)
      (fun j _ => primitive_step hseg h0 hv hg hg' hx j)
  rw [PPT.Analytic.total_scale,PPT.Analytic.total_scale] at h
  exact le_trans h (mul_le_mul_of_nonneg_left
    (primitive_series (le_trans h0 hv) hz N) (sq_nonneg (a := v)))

theorem factor_nn {z : R} (h0 : 0 ≤ z) (hz : z < 1) : 0 ≤ primitiveFactor z :=
  nn_div (by grind) (by grind)

theorem primitive_radius [Roots R] {v x z g : R} {p : Nat → C R}
    (hseg : Segment v x p) (h0 : 0 ≤ v) (hv : v ≤ z) (hz : z < 1)
    (hg : 0 < g) (hg' : g ≤ 1) (hx : g ≤ 1+x) (N : Nat) :
    band N p ≤ (root (primitiveFactor z)/g * v)^2 := by
  have h := primitive_band hseg h0 hv hz hg hg' hx N
  have hq := Field.div_mul_cancel (x := root (primitiveFactor z)) (show g≠0 by grind)
  have hh := congrArg (fun y => v^2*y^2) hq
  rw [Roots.sq _ (factor_nn (le_trans h0 hv) hz)] at hh
  have hgg : 0 < g^2 := by rw [Semiring.pow_two]; exact mul_pos hg hg
  rw [← mul_le_mul_iff_of_pos_left hgg]
  grind


variable [Roots R] {a U x y w : R} {limit : Option R}

omit [Roots R] in
theorem gap_bounds (ha : 0 < a) (hu : 0 ≤ U) : 0 < gap a U ∧ gap a U ≤ 1 := by
  have hd : 0 < 2+U+2*a := by grind
  have hq : U/(2+U+2*a)<1 := by
    rw [Field.div_eq_mul_inv,mul_inv_lt_iff_lt_mul _ _ hd]
    grind
  have := nn_div hu hd
  unfold gap
  grind

theorem cap_bounds (ha : 0 < a) (ha' : a ≤ 7/10) (hu : 0 ≤ U)
    (hl : ∀ l, limit = some l → 0 ≤ l) :
    0 ≤ cap a U (coef a) limit ∧ cap a U (coef a) limit < 1 := by
  have hd : 0 < 2+U+2*a := by grind
  have h0 : 0 ≤ PPT.Finite.phase a U := nn_div (by grind) hd
  have h1 : PPT.Finite.phase a U < 1 := by
    unfold PPT.Finite.phase
    rw [Field.div_eq_mul_inv,mul_inv_lt_iff_lt_mul _ _ hd]
    grind
  cases limit with
  | none => exact ⟨h0,h1⟩
  | some l =>
    have hb := coef_lower a
    have hh := mul_nonneg (show 0 ≤ coef a by grind) (hl l rfl)
    have := mul_nonneg hu hu
    simp only [cap,smaller]
    split <;> grind

def slope (a U : R) (limit : Option R) :=
  root (primitiveFactor (cap a U (coef a) limit)) / gap a U

theorem slope_nn (ha : 0 < a) (hu : 0 ≤ U) (l : Option R) :
    0 ≤ slope a U l := nn_div (Roots.nn _) (gap_bounds ha hu).1

theorem sector_projection (s : Sector a U x y w)
    (hl : ∀ l, limit = some l → 0 ≤ l)
    (hlim : ∀ l, limit = some l → Geometry.defect x y w ≤ l)
    (p : Nat → C R) (hseg : Segment (qnorm x y) (qreal x y) p)
    (N : Nat) (d : Bool → Nat → C R) (e : Bool) :
    aligned N (d e) p ≤
      root (combined N d)*slope a U limit*(coef a*Geometry.defect x y w + U*w/16) := by
  obtain ⟨hphase,hreal,hcover,hcap⟩ := cayley_bounds s
  have hu : 0 ≤ U := le_trans s.radius.nn s.radius.le
  obtain ⟨hg,hg'⟩ := gap_bounds s.pos hu
  have hx : gap a U ≤ 1+qreal x y := by
    unfold gap
    have h : -U/(2+U+2*a) = -(U/(2+U+2*a)) := by
      rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
      grind
    grind
  have hv : qnorm x y ≤ cap a U (coef a) limit := by
    cases limit with
    | none => exact hphase
    | some l => exact hcap l (hlim _ rfl)
  have h0 : 0 ≤ qnorm x y := nn_div s.base.2.1 s.base.1
  have hz := (cap_bounds s.pos s.cutoff hu hl).2
  have hm := primitive_radius hseg h0 hv hz hg hg' hx N
  have hpos := slope_nn s.pos hu limit
  have hs : 0 ≤ combined N d := le_trans (band_nonnegative N (d true)) (band_side N d true)
  have hd := mode_projection N d e p (Roots.nn _) (mul_nonneg hpos h0) (Roots.sq _ hs).symm hm
  have hww := mul_le_mul_of_nonneg_right s.radius.le s.radius.nn
  have hq : qnorm x y ≤ coef a*Geometry.defect x y w + U*w/16 := by grind
  have := mul_le_mul_of_nonneg_left hq (mul_nonneg (Roots.nn (combined N d)) hpos)
  grind

end Phase

end
end PPT.Finite

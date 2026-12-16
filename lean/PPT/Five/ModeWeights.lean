import PPT.Finite.ModeWeights

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Finite bands in the primitive estimate

Index j here denotes the odd frequency 2j+3. The two frequencies of
absolute value one have negative signed weight and are not in the band.
-/
namespace Five
open PPT.Analytic PPT.Finite.Phase

def modeWeight (R : Type u) [Lean.Grind.Field R] (j : Nat) : R :=
  (2*(j:R)+3)^2 - 3/2

def multiplier (R : Type u) [Lean.Grind.Field R] (j : Nat) : R :=
  if j=0 then 15/2 else 16

def primitiveFactor (z : R) := (15/2+17/2*z)/(1-z)

def band (N : Nat) (d : Nat → C R) : R :=
  PPT.Analytic.total (List.range N) (fun j => modeWeight R j*norm (d j))

def combined (N : Nat) (d : Bool → Nat → C R) : R :=
  band N (d false) + band N (d true)

def aligned (N : Nat) (d p : Nat → C R) : R :=
  PPT.Analytic.total (List.range N) (fun j => modeWeight R j*pair false (d j) (p j))

theorem mode_nonnegative (j : Nat) : 0 ≤ modeWeight R j := by
  have hn := natCast_nonneg (R := R) (a := j)
  have := le_sq (show (0:R) ≤ 3 by grind) (show (3:R) ≤ 2*(j:R)+3 by grind)
  unfold modeWeight
  grind

theorem band_nonnegative (N : Nat) (d : Nat → C R) : 0 ≤ band N d :=
  total_nn _ (fun j _ => mul_nonneg (mode_nonnegative j) (norm_nn (d j)))

theorem band_side (N : Nat) (d : Bool → Nat → C R) (e : Bool) :
    band N (d e) ≤ combined N d := by
  have := band_nonnegative N (d true)
  have := band_nonnegative N (d false)
  unfold combined
  cases e <;> grind

theorem first_multiplier (j : Nat) :
    0 ≤ multiplier R j ∧ 4*modeWeight R j ≤ multiplier R j*((j:R)+2)^2 := by
  have hn := natCast_nonneg (R := R) (a := j)
  unfold modeWeight multiplier
  split
  next hj => subst j; rw [Semiring.natCast_zero]; grind
  next _ => grind

theorem mode_power {v z : R} (h0 : 0 ≤ v) (hv : v ≤ z) (j : Nat) :
    0 ≤ v^j ∧ v^j ≤ z^j := by
  induction j with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; grind
  | succ j ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    have hm := mul_le_mul_of_nonneg_left hv ih.1
    have := mul_le_mul_of_nonneg_right ih.2 (show 0 ≤ z by grind)
    exact ⟨mul_nonneg ih.1 h0,by grind⟩

theorem primitive_series {z : R} (hz : 0 ≤ z) (hz' : z < 1) (N : Nat) :
    PPT.Analytic.total (List.range N) (fun j => multiplier R j*z^j) ≤ primitiveFactor z := by
  have geom (k : Nat) :
      PPT.Analytic.total (List.range k) (fun j => z^j)*(1-z)=1-z^k := by
    induction k with
    | zero => rw [Semiring.pow_zero]; simp only [List.range_zero,total_nil]; grind
    | succ k ih =>
      rw [List.range_succ,total_append_real,PPT.Analytic.total_cons,PPT.Analytic.total_nil,
        Semiring.pow_succ]
      grind
  unfold primitiveFactor
  rw [le_div (show 0<1-z by grind)]
  cases N with
  | zero => simp only [List.range_zero,PPT.Analytic.total_nil]; grind
  | succ N =>
    rw [List.range_succ_eq_map,PPT.Analytic.total_cons,total_map]
    have he (j : Nat) : multiplier R (j+1)*z^(j+1) = 16*z*z^j := by
      simp only [multiplier,Nat.succ_ne_zero,ite_false,Semiring.pow_succ]
      grind
    simp only [Nat.succ_eq_add_one,he,PPT.Analytic.total_scale,Semiring.pow_zero]
    rw [show multiplier R 0 = 15/2 by simp [multiplier]]
    have h := congrArg (fun y => (16:R)*z*y) (geom N)
    have := (mode_power hz (le_refl _) (N+1)).1
    rw [Semiring.pow_succ] at this
    grind


theorem mode_quadratic (N : Nat) (d p : Nat → C R) (a b : R) :
    0 ≤ a^2*band N d - (2*a*b)*aligned N d p + b^2*band N p := by
  unfold band aligned
  rw [← PPT.Analytic.total_scale,← PPT.Analytic.total_scale,
    ← PPT.Analytic.total_scale,← PPT.Analytic.total_sub,← PPT.Analytic.total_add]
  apply total_nn
  intro j _
  have hn := mul_nonneg (mode_nonnegative j)
    (norm_nn (plus (PPT.Finite.Phase.scale a (d j)) (PPT.Finite.Phase.flip (PPT.Finite.Phase.scale b (p j)))))
  simp only [norm,plus,PPT.Finite.Phase.scale,PPT.Finite.Phase.flip,pair,Bool.false_eq_true,ite_false] at hn ⊢
  grind

theorem mode_cauchy (N : Nat) (d p : Nat → C R) :
    (aligned N d p)^2 ≤ band N d*band N p := by
  let V := band N d
  let W := band N p
  let Z := aligned N d p
  have hv : 0 ≤ V := band_nonnegative N d
  have hw : 0 ≤ W := band_nonnegative N p
  have h (a b : R) : 0 ≤ a^2*V-(2*a*b)*Z+b^2*W := mode_quadratic _ _ _ a b
  change Z^2 ≤ V*W
  by_cases hp : 0<W
  · rw [← mul_le_mul_iff_of_pos_left hp]
    have := h W Z
    grind
  by_cases hd : 0<V
  · rw [← mul_le_mul_iff_of_pos_left hd]
    have := h Z V
    grind
  have := h 1 1
  have := h 1 (-1)
  have he : Z=0 := by grind
  grind

theorem mode_projection (N : Nat) (d : Bool → Nat → C R) (e : Bool)
    (p : Nat → C R) {x y : R}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : combined N d=x^2) (hp : band N p ≤ y^2) :
    aligned N (d e) p ≤ x*y := by
  apply PPT.Finite.of_sq (mul_nonneg hx hy)
  have h₁ := mul_le_mul_of_nonneg_right (band_side N d e) (band_nonnegative N p)
  have h₂ := mul_le_mul_of_nonneg_left hp (sq_nonneg (a := x))
  have h := mode_cauchy N (d e) p
  rw [hd] at h₁
  grind

variable [Roots R]
open Roots (root)

/-- The sharpened complex line integral supplies this chord constant. -/
def ChordSegment (q J : R) (p : Nat → C R) : Prop :=
  ∀ j : Nat, ((j:R)+2)^2*norm (p j) ≤ 4*J^2*q^(j+2)

omit [Roots R] in
theorem chord_step {q J : R} {p : Nat → C R}
    (hseg : ChordSegment q J p) (h0 : 0 ≤ q) (j : Nat) :
    modeWeight R j*norm (p j) ≤ (q*J)^2*(multiplier R j*q^j) := by
  let k := (j:R)+2
  have hk : 0 < k := by unfold k; have := natCast_nonneg (R:=R) (a:=j); grind
  have hk' : 0 < k^2 := by rw [Semiring.pow_two]; exact mul_pos hk hk
  have he := hseg j
  change k^2*norm (p j) ≤ 4*J^2*q^(j+2) at he
  rw [Semiring.pow_add] at he
  have hw := mul_le_mul_of_nonneg_left he (mode_nonnegative j)
  have hj := (mode_power h0 (le_refl _) j).1
  have hNN := mul_nonneg (sq_nonneg (a:=J)) (mul_nonneg hj (sq_nonneg (a:=q)))
  have ha := mul_le_mul_of_nonneg_right (first_multiplier (R:=R) j).2 hNN
  rw [← mul_le_mul_iff_of_pos_left hk']
  change 4*modeWeight R j*(J^2*(q^j*q^2)) ≤ multiplier R j*k^2*(J^2*(q^j*q^2)) at ha
  grind

theorem chord_band {q J : R} {p : Nat → C R}
    (hseg : ChordSegment q J p) (h0 : 0 ≤ q) (hq : q < 1) (N : Nat) :
    band N p ≤ (q*J*root (primitiveFactor q))^2 := by
  have h := PPT.Analytic.total_mono (List.range N)
      (fun j _ => chord_step hseg h0 j)
  rw [PPT.Analytic.total_scale] at h
  have he := le_trans h (mul_le_mul_of_nonneg_left (primitive_series h0 hq N)
    (sq_nonneg (a:=q*J)))
  have hP : 0 ≤ primitiveFactor q := PPT.Finite.nn_div (by grind) (by grind)
  rw [CommSemiring.mul_pow, Roots.sq _ hP]
  exact he

#print axioms chord_band

end Five

end
end PPT.Finite


import PPT.Finite.GainProjection
import PPT.CayleyInput

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Charging the gain to the disk defect

The Cayley losses have positive denominators and are controlled by
the same leading trace-square defect used in the pressure bound.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics
variable {K : Type} [Field K] [Hermitian K] {I : Type}

theorem cayley_loss (L : Coordinates K R) (x : K) (hp : 0 < L.re x) :
    ((1+L.re x)^2+(L.im x)^2)*L.re (cayley x) = 1-L.re (sq x) := by
  have he : sq (1+x)*cayley x = (1-x)*bar (1+x) := by
    rw [sq,Semiring.mul_assoc,CommSemiring.mul_comm _ (cayley x),
      ← Semiring.mul_assoc,cayley_den x (signed_den L x hp)]
  have hs : (1-x)*bar (1+x) = 1-x+bar x-sq x := by
    rw [sq,Hermitian.bar_add,Hermitian.bar_one]
    grind
  have hu : sq (1+x) = 1+x+bar x+sq x := by
    rw [sq,sq,Hermitian.bar_add,Hermitian.bar_one]
    grind
  have hh := congrArg L.re he
  rw [L.real_mul _ _ (Squares.norm _).real,hs,hu,L.toReadout.sub,L.add,
      L.add,L.add,L.add,L.toReadout.sub,L.one,L.real_bar,L.norm] at hh
  rw [L.norm]
  grind

theorem cayley_charge (L : Coordinates K R) (x : K) (hp : 0 < L.re x)
    (hu : L.re (sq x) ≤ 1) {t : R} (ha : t^2 ≤ L.re (x*x)) :
    (1+t)^2 * L.re (cayley x) ≤ 1-L.re (x*x) := by
  have hi := sq_nonneg (a := L.im x)
  have he := cayley_loss L x hp
  have hpos := sq_nonneg (a := L.re x)
  have hw : 0 < (1+L.re x)^2+(L.im x)^2 := by grind
  have hn : 0 ≤ L.re (cayley x) := by
    rw [← mul_le_mul_iff_of_pos_left hw]
    grind
  rw [L.second] at ha ⊢
  have hxt := PPT.Finite.of_sq (show 0 ≤ L.re x by grind)
      (show t^2 ≤ (L.re x)^2 by grind)
  have hs : (1+t)^2 ≤ (1+L.re x)^2+(L.im x)^2 := by grind
  have hq := mul_le_mul_of_nonneg_right hs hn
  rw [L.norm] at he
  grind

theorem oriented_charge (L : Coordinates K R) (z : K) (e : Bool)
    (he : if e then 0 < L.re z else L.re z < 0)
    (hu : L.re (sq z) ≤ 1) {t : R} (ha : t^2 ≤ L.re (z*z)) :
    (1+t)^2 * L.re (cayley (signK e*z)) ≤ 1-L.re (z*z) := by
  have hx : signK e*z*(signK e*z)=z*z := by cases e <;> simp [signK] <;> grind
  have hn : sq (signK e*z)=sq z := by
    cases e
    · have h : signK false*z = -z := by simp [signK]; grind
      rw [h,sq,sq,bar_neg]
      grind
    · simp [signK,Semiring.one_mul]
  have hc := cayley_charge L (signK e*z) (signed_positive L e z he)
      (by rw [hn]; exact hu) (by rw [hx]; exact ha)
  rwa [hx] at hc


theorem projection_count (L : Coordinates K R) (s : List I) (z : I → K) (e : I → Bool)
    (he : ∀ i ∈ s, if e i then 0 < L.re (z i) else L.re (z i) < 0)
    (hu : ∀ i ∈ s, L.re (sq (z i)) ≤ 1) {t : R} (ht : 0 ≤ t)
    (ha : PPT.Analytic.total s (fun i => 1-L.re (z i*z i))=1-t^2) :
    (s.length:R) - skew t ≤ L.re (PPT.total s (fun i =>
       1-cayley (signK (e i)*z i))) := by
  have hn (i : I) (hi : i ∈ s) : 0 ≤ 1-L.re (z i*z i) := by
    have hu' := hu i hi
    have := sq_nonneg (a := L.im (z i))
    rw [L.norm] at hu'
    rw [L.second]
    grind
  have hq (i : I) (hi : i ∈ s) := each_le_total s hn hi
  have bound (i : I) (hi : i ∈ s) :
      (1+t)^2 * L.re (cayley (signK (e i)*z i)) ≤ 1-L.re (z i*z i) := by
    apply oriented_charge L (z i) (e i) (he i hi) (hu i hi)
    have := hq i hi
    grind
  have hsum := PPT.Analytic.total_mono s bound
  rw [PPT.Analytic.total_scale,ha] at hsum
  have hk : skew t*(1+t)=1-t := Field.div_mul_cancel (show 1+t≠0 by grind)
  have heq : (1+t)^2*skew t=1-t^2 := by
    have := congrArg (fun y => (1+t)*y) hk
    grind
  rw [← heq,mul_le_mul_iff_of_pos_left (show 0<(1+t)^2 by
    have := mul_pos (show 0<1+t by grind) (show 0<1+t by grind); grind)] at hsum
  rw [L.toReadout.total_real]
  simp only [L.toReadout.sub,L.one,PPT.Analytic.total_sub,PPT.Analytic.total_const]
  grind

variable [Roots R] {Θ : Type} {n m : Nat}
open Roots

theorem projection_defect (H : BalancedInput K R Θ n m) (hd : 6 ≤ n) :
    (n:R) - skew (root H.α) ≤ H.coord.re (PPT.total (List.finRange n) (fun i =>
      1-cayley (signK (H.side i)*H.z i))) := by
  obtain ⟨hu,_,hs⟩ := diagonal_data _ H.V H.W H.z H.inverse H.leading
  have ha : 0 < H.α :=
    (leading_scalars H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
      H.normalized H.phase H.orientation).2.2.2.1
  have bound (i : Fin n) (_hi : i ∈ List.finRange n) : H.coord.re (sq (H.z i)) ≤ 1 := by
    have h := H.coord.pos _ (unit_disk H.Y H.disk 0 _ (hu i))
    rw [H.coord.toReadout.sub,H.coord.one] at h
    grind
  have key : PPT.Analytic.total (List.finRange n) (fun i =>
      1-H.coord.re (H.z i*H.z i)) = 1-(root H.α)^2 := by
    rw [PPT.Analytic.total_sub,PPT.Analytic.total_const,List.length_finRange,
      Roots.sq _ (show 0 ≤ H.α by grind)]
    unfold BalancedInput.α defect
    rw [hs,sigma_total,H.coord.toReadout.total_real]
    grind
  have h := projection_count H.coord _ H.z H.side (fun i _ => H.sides hd i) bound
      (Roots.nn _) key
  rw [List.length_finRange] at h
  exact h

end Phase

end
end PPT.Finite

import PPT.AngularNorm

/-!
# Exact fourth moment of one angular resolvent

Write Z for the rotated scalar and r for the scalar resolvent.
The pointwise identities
    (conj z+z)|r|² = conj Z+Z,  1+|Z|² = (1+|z|²)|r|²
give the fourth moment of r by squaring the first identity and taking
the mean. The coefficient is obtained without evaluating a fourth-power
series or an integral.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
open PPT.Bridge.Harmonics
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I Θ : Type} {n m v : Nat}

variable {E : Average Θ K}

namespace Angles
variable (A : Angles E) (L : Coordinates K R) (hR : Arch R) {e : Bool} {z : K}

theorem scale_norm (hz : Side L e z) (t : Θ) :
    1+sq (A.rot z t) = (1+sq z)*sq (A.res z t) := by
  have he := rotate_pair (A.hc t) (A.hq t) (A.ht t) (A.res z t) (z*A.res z t)
  rw [show A.c t*A.res z t+A.q t*(z*A.res z t) =
       (A.c t+A.q t*z)*A.res z t by grind,A.resolve_res L hz t,
      show A.q t*A.res z t+A.c t*(z*A.res z t) = A.rot z t by unfold rot; grind,
      show sq (1:K)=1 by rw [sq,Hermitian.bar_one,Semiring.one_mul],sq_mul] at he
  grind

theorem signed_moment (hz : Side L e z) (t : Θ) :
    (bar z+z)*sq (A.res z t) = bar (A.rot z t)+A.rot z t := by
  have hh := A.pointwise_exchange L hz hz t
  unfold sq
  grind

theorem square_moment (hz : Side L e z) (t : Θ) :
    ((bar z+z)*(bar z+z))*sq (A.res z t*A.res z t) =
      bar (A.rot z t*A.rot z t) + A.rot z t*A.rot z t +
      2*((1+sq z)*sq (A.res z t)-1) := by
  have ht := congrArg (fun a => a*a) (A.signed_moment L hz t)
  rw [← A.scale_norm L hz t,sq_mul,Hermitian.bar_mul]
  unfold sq at *
  grind

include hR in
theorem fourth_cleared (hz : Side L e z) :
    ((bar z+z)*(bar z+z)*(bar z+z)) * E.eval (fun t => sq (A.res z t*A.res z t)) =
      4*signK e*(1+sq z) := by
  have h1 := congrArg E.eval (funext (A.signed_moment L hz))
  have h2 := congrArg E.eval (funext (A.square_moment L hz))
  have hu := A.regular_rot L hz
  obtain ⟨he,hq⟩ := A.scalar_moments L hR hz
  rw [E.scale,E.add,A.star hu,he,sign_bar] at h1
  rw [E.scale,E.add,E.add,A.star (A.mul hu hu),hq,Hermitian.bar_one,E.scale,
    avg_sub,E.scale,A.unital] at h2
  have := congrArg (fun b => b*(bar z+z)) h2
  have := congrArg (fun b => b*(1+sq z)) h1
  grind

include hR in
theorem real_fourth (hz : Side L e z) :
    2*(magnitude (L.re z))^3 * L.re (E.eval (fun t => sq (A.res z t*A.res z t))) =
      1+L.re (sq z) := by
  let d := bar z + z
  have hd : bar d = d := by unfold d; rw [Hermitian.bar_add,Hermitian.bar_bar]; grind
  have h2 : bar (d*d) = d*d := by rw [Hermitian.bar_mul,hd]
  have h3 : bar (d*d*d) = d*d*d := by rw [Hermitian.bar_mul,h2,hd]
  have h4 : bar (4:K) = 4 := by
    rw [show (4:K)=(1+1)+(1+1) by grind]
    simp only [Hermitian.bar_add,Hermitian.bar_one]
  have hs : bar (4*signK e:K) = 4*signK e := by rw [Hermitian.bar_mul,h4,sign_bar]
  have hh := congrArg L.re (A.fourth_cleared L hR hz)
  rw [L.real_mul _ _ h3,L.real_mul _ _ h2,L.real_mul _ _ hd,L.real_mul _ _ hs,
    L.real_mul _ _ h4,L.toReadout.four,real_sign,L.add 1 _,L.one] at hh
  have hr : L.re d = L.re z+L.re z := by unfold d; rw [L.add,L.real_bar]
  rw [show L.re (bar z + z) = L.re z + L.re z from hr] at hh
  unfold magnitude
  cases e <;> simp only [Side,↓reduceIte,sign] at hz hh <;> split <;> grind


def centered (z : K) (t : Θ) := A.rot z t*A.rot z t - 1

theorem regular_centered (hz : Side L e z) : A.regular (A.centered z) :=
  A.toTestMean.sub (A.mul (A.regular_rot L hz) (A.regular_rot L hz)) (A.regular_const _)

theorem centered_mode (hz : Side L e z) (t : Θ) :
    A.centered z t = (z*z-1)*(A.res z t*A.res z t) := by
  have hh := congrArg (fun x => x*x) (A.resolve_res L hz t)
  have he := congrArg (fun x => x*((z*z-1)*(A.res z t*A.res z t))) (A.ht t)
  unfold centered rot
  grind

theorem numerator (z : K) :
    L.re (sq (z*z-1)) =
      2*(1-(magnitude (L.re z))^2+(L.im z)^2)-2*(1-L.re (sq z))+(1-L.re (sq z))^2 := by
  have h : sq (z*z-1) = sq z*sq z+1-z*z-bar (z*z) := by
    simp only [sq,bar_sub,Hermitian.bar_mul,Hermitian.bar_one]
    grind
  rw [h,L.toReadout.sub,L.toReadout.sub,L.add,L.one,L.real_mul _ _ (Squares.norm z).real,
    L.real_bar,L.second,(magnitude_laws _).2.2.2.1]
  grind

variable [PPT.Finite.Roots R]

include hR in
theorem mode_value (hz : Side L e z) :
    2*(magnitude (L.re z))^3*(TestMean.rms L.toReadout E (A.centered z))^2 =
      (2*(1-(magnitude (L.re z))^2+(L.im z)^2)-2*(1-L.re (sq z))+(1-L.re (sq z))^2)*
      (2-(1-L.re (sq z))) := by
  rw [A.toTestMean.rms_sq L.toReadout (A.regular_centered L hz)]
  unfold TestMean.mass
  simp only [A.centered_mode L hz,sq_mul]
  rw [E.scale,L.real_mul _ _ (Squares.norm (z*z-1)).real,numerator]
  have h := A.real_fourth L hR hz
  have hh := congrArg (fun x => (2*(1-(magnitude (L.re z))^2+(L.im z)^2)-
    2*(1-L.re (sq z))+(1-L.re (sq z))^2)*x) h
  simp only [sq_mul] at hh
  grind

include hR in
theorem mode_data (hz : Side L e z) (hu : L.re (sq z) ≤ 1) :
    PPT.Analytic.Mode (1-(magnitude (L.re z))^2+(L.im z)^2) (1-L.re (sq z))
      (magnitude (L.re z)) (TestMean.rms L.toReadout E (A.centered z)) := by
  have hn := L.norm z
  have ht := magnitude_laws (L.re z)
  have hm := ht.2.2.2.1
  have hi := sq_nonneg (a := L.im z)
  exact ⟨by grind,by grind,by grind,ht.1,by grind,PPT.Finite.Roots.nn _,A.mode_value L hR hz⟩


end Angles

namespace BalancedInput
variable [PPT.Finite.Roots R] (H : BalancedInput K R Θ n m) (A : Angles H.E)
  (hR : Arch R) (hd : 6 ≤ n) (hr : ∀ t i, H.r t i = (A.c t + A.q t*H.z i)⁻¹)

include hr in
omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [PPT.Finite.Roots R] in
theorem angular_mode_sum (t : Θ) :
    traceSq (H.turn A.c A.q t) - (n:K) =
      total (List.finRange n) (fun i => A.centered (H.z i) t) := by
  have he : traceSq (H.turn A.c A.q t) =
       total (List.finRange n) (fun i => H.rotatedValue A.c A.q t i * H.rotatedValue A.c A.q t i) :=
    response_matrix H.V H.W H.inverse _ _
  have hx : total (List.finRange n) (fun _ => (1:K)) = (n:K) := by
    simpa only [tr,Frame.fin,eye,ite_true] using tr_eye n K
  rw [he]
  simp only [Angles.centered,total_sub,hx,rotatedValue,Angles.rot,Angles.res,hr]

include hd hr hR in
theorem angular_mode_bound :
    H.derivative (H.turn A.c A.q) ≤
      ((1/(n:R))*PPT.Analytic.total (List.finRange n)
       (fun i => TestMean.rms H.coord.toReadout H.E (A.centered (H.z i))))^2 := by
  rw [H.angular_centered A hR hd hr]
  simp only [H.angular_mode_sum A hr,mean]
  have hb := A.toTestMean.rms_total H.coord.toReadout (List.finRange n)
      (fun t i => A.centered (H.z i) t) (fun i => A.regular_centered H.coord (H.sides hd i))
  have := mul_le_mul_of_nonneg_left hb (sq_nonneg (a := 1/(n:R)))
  grind

include hd hr hR in
theorem angular_modes :
    PPT.Analytic.ModeData (1/(n:R)) H.α (H.derivative (H.turn A.c A.q)) := by
  have hx := (PPT.Finite.reciprocal (PPT.Finite.six (R := R) hd)).1
  obtain ⟨hz,ht,hs⟩ := diagonal_data _ H.V H.W H.z H.inverse H.leading
  obtain ⟨_,_,_,hD,_⟩ := signed_disk_given H.coord H.Y H.disk 0 hx H.z hz ht hs
  refine ⟨Fin n,List.finRange n,
    fun i => 1-(magnitude (H.coord.re (H.z i)))^2+(H.coord.im (H.z i))^2,
    fun i => 1-H.coord.re (sq (H.z i)),fun i => magnitude (H.coord.re (H.z i)),
    fun i => TestMean.rms H.coord.toReadout H.E (A.centered (H.z i)),hD.1,
    hD.2.2.1,?_,H.angular_mode_bound A hR hd hr⟩
  intro i _
  have hu := H.coord.pos _ (unit_disk H.Y H.disk 0 (H.z i) (hz i))
  rw [H.coord.toReadout.sub,H.coord.one] at hu
  exact A.mode_data H.coord hR (H.sides hd i) (by grind)

/-- The large-dimension test no longer assumes the head bound. Only
the mixed estimate, the common tail and the angular setup remain. -/
def RawMixed (Z : Θ → Matrix n K) : Prop :=
  let ξ := 1/(n:R)
  let μ := traceMagnitude H.coord (H.Y 0)
  let r := imTrace H.coord (H.Y 0) ξ
  ∃ C : R, H.mixed Z ≤ H.β*C ∧
    PPT.Analytic.Mixed ξ H.α (PPT.Finite.Roots.root H.α) (rootMoment H.α) μ r C

include hr hR in
theorem large_angular_exclusion (hd' : 32 ≤ n)
    (hw : H.TailBound) (hu : H.RawMixed (H.turn A.c A.q)) : False := by
  have hs : 6 ≤ n := by omega
  apply H.angle_exclusion A hs hr hw
  unfold Measured
  rw [ite_eq_right (by omega)]
  obtain ⟨C,hC,hm⟩ := hu
  exact ⟨_,C,le_refl _,hC,.inr (H.angular_modes A hR hs hr),hm⟩


end BalancedInput

/-- All angular objects are instantiated by the constructor, leaving
only the tail and mixed estimates in the large-dimension branch. -/
theorem normalized_large_exclusion [PPT.Finite.Roots R] (L : Coordinates K R) (hR : Arch R)
    (alg : EigenvalueExists K) (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 32 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0)))
    (V W : Matrix n K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W))
    (A : Angles E)
    (hu : let H := from_angles L hR alg a Y ppt disk (by omega) hw hs hphase hreal V W z h hdiag A
      H.TailBound ∧ H.RawMixed (H.turn A.c A.q)) : False :=
  let H := from_angles L hR alg a Y ppt disk (by omega) hw hs hphase hreal V W z h hdiag A
  H.large_angular_exclusion A hR (fun _ _ => rfl) hd hu.1 hu.2

end
end PPT.Inertia

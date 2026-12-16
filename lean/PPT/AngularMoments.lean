import PPT.TestMean

/-!
# Vanishing one-sided modes of the scalar angular resolvent

Write s = ±1 for the sign of the eigenvalue's real part. For
u = c − s q, w = u² and p = (1−s z)/(1+s z), the angular response
satisfies (1+p w) r = (1+p)u. All nonnegative shifts of u r have
zero mean, so the first two moments of the rotated eigenvalue can
be evaluated without summing a series.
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

/-- Only the positive even harmonics in either orientation occur. -/
structure Angles (E : Average Θ K) extends TestMean E where
  c : Θ → K
  q : Θ → K
  hc : ∀ t, bar (c t) = c t
  hq : ∀ t, bar (q t) = -q t
  ht : ∀ t, c t*c t-q t*q t = 1
  rc : regular c
  rq : regular q
  harmonic : ∀ e : Bool, ∀ k : Nat,
    E.eval (fun t => ((c t-signK e*q t)^2)^(k+1)) = 0

namespace Angles
variable (A : Angles E)

def u (e : Bool) (t : Θ) := A.c t - signK e*A.q t
def w (e : Bool) (t : Θ) := A.u e t ^ 2
def res (z : K) (t : Θ) := (A.c t + A.q t*z)⁻¹
def rot (z : K) (t : Θ) := (A.q t + A.c t*z)*A.res z t

theorem regular_u (e : Bool) : A.regular (A.u e) :=
  A.toTestMean.sub A.rc (A.mul (A.regular_const _) A.rq)

theorem regular_w (e : Bool) : A.regular (A.w e) :=
  A.toTestMean.power (A.regular_u e) 2

theorem unit_u (e : Bool) (t : Θ) : sq (A.u e t) = 1 := by
  unfold u sq
  rw [bar_sub,Hermitian.bar_mul,A.hq,A.hc,sign_bar]
  have h := A.ht t
  cases e <;> simp only [signK,↓reduceIte] <;> grind

theorem unit_w (e : Bool) (t : Θ) : sq (A.w e t) = 1 := by
  have he : A.w e t = A.u e t * A.u e t := by unfold w; grind
  rw [he,sq_mul,A.unit_u,Semiring.one_mul]

theorem silent_w (e : Bool) : Silent E (A.w e) (A.w e) := by
  intro k
  simp only [← Semiring.pow_succ,w,u]
  exact A.harmonic e k

theorem opposite {e f : Bool} (h : e ≠ f) (t : Θ) : bar (A.u e t) = A.u f t := by
  unfold u
  rw [bar_sub,Hermitian.bar_mul,A.hq,A.hc,sign_bar]
  cases e <;> cases f <;> simp [signK] at h ⊢ <;> grind

variable (L : Coordinates K R) (hR : Arch R) {e : Bool} {z : K}

def Side (L : Coordinates K R) (e : Bool) (z : K) :=
  if e then 0 < L.re z else L.re z < 0

theorem denominator (hz : Side L e z) (t : Θ) : A.c t + A.q t*z ≠ 0 := by
  apply angular_nonzero L _ _ _ (A.hc t) (A.hq t) (A.ht t)
  unfold Side at hz
  split at hz <;> grind

theorem regular_res (hz : Side L e z) : A.regular (A.res z) :=
  A.inv (A.add A.rc (A.mul A.rq (A.regular_const _))) (A.denominator L hz)

theorem regular_rot (hz : Side L e z) : A.regular (A.rot z) :=
  A.mul (A.add A.rq (A.mul A.rc (A.regular_const _))) (A.regular_res L hz)

theorem resolve_res (hz : Side L e z) (t : Θ) :
    (A.c t + A.q t*z)*A.res z t = 1 := Field.mul_inv_cancel (A.denominator L hz t)

theorem resolvent_relation (hz : Side L e z) (t : Θ) :
    let p := cayley (signK e*z)
    (1+p*A.w e t)*A.res z t = (1+p)*A.u e t := by
  let p := cayley (signK e*z)
  have he : (1+signK e*z)*p = 1-signK e*z :=
    cayley_den _ (signed_den L _ (signed_positive L e z hz))
  have hr := A.resolve_res L hz t
  have hu : (1+p)*(A.c t + A.q t*z) = bar (A.u e t) + p*A.u e t := by
    unfold u
    rw [bar_sub,Hermitian.bar_mul,A.hq,A.hc,sign_bar]
    cases e <;> simp only [signK,↓reduceIte] at he ⊢ <;> grind
  have hx : (1+p*A.w e t) = A.u e t * ((1+p)*(A.c t + A.q t*z)) := by
    rw [hu]
    have ht := A.unit_u e t
    unfold sq at ht
    unfold w
    grind
  change (1+p*A.w e t)*A.res z t = (1+p)*A.u e t
  rw [hx,Semiring.mul_assoc,Semiring.mul_assoc,hr]
  grind

theorem rotation_relation (hz : Side L e z) (t : Θ) :
    A.rot z t - signK e = (z-signK e)*(A.u e t*A.res z t) := by
  have hr := A.resolve_res L hz t
  unfold rot u
  cases e <;> simp only [signK,↓reduceIte] <;> grind

include hR in
theorem silent_res (hz : Side L e z) :
    Silent E (A.w e) (fun t => A.u e t*A.res z t) := by
  let p := cayley (signK e*z)
  apply A.toTestMean.resolve L.toReadout hR (A.regular_w e) (A.unit_w e)
    (A.mul (A.regular_u e) (A.regular_res L hz)) p
    (signed_cayley L _ (signed_positive L e z hz))
  have he : (fun t => (1+p*A.w e t)*(A.u e t*A.res z t)) =
      (fun t => (1+p)*A.w e t) := by
    funext t
    have hh : (1+p*A.w e t)*A.res z t = (1+p)*A.u e t := A.resolvent_relation L hz t
    have := congrArg (fun x => A.u e t*x) hh
    unfold w at *
    grind
  rw [he]
  exact (A.silent_w e).scale _

include hR in
theorem silent_rot (hz : Side L e z) :
    Silent E (A.w e) (fun t => A.rot z t - signK e) := by
  simp only [A.rotation_relation L hz]
  exact (A.silent_res L hR hz).scale _


include hR in
theorem silent_product (hz : Side L e z) {f : Θ → K} (hf : A.regular f)
    (hs : Silent E (A.w e) f) :
    Silent E (A.w e) (fun t => (A.rot z t-signK e)*f t) := by
  let p := cayley (signK e*z)
  apply A.toTestMean.resolve L.toReadout hR (A.regular_w e) (A.unit_w e)
    (A.mul (A.toTestMean.sub (A.regular_rot L hz) (A.regular_const _)) hf) p
    (signed_cayley L _ (signed_positive L e z hz))
  have he : (fun t => (1+p*A.w e t)*((A.rot z t-signK e)*f t)) =
      (fun t => ((z-signK e)*(1+p))*(A.w e t*f t)) := by
    funext t
    rw [A.rotation_relation L hz]
    have hh : (1+p*A.w e t)*A.res z t = (1+p)*A.u e t := A.resolvent_relation L hz t
    have := congrArg (fun x => (z-signK e)*A.u e t*f t*x) hh
    unfold w at *
    grind
  rw [he]
  exact hs.next.scale _

include hR in
theorem scalar_moments (hz : Side L e z) :
    E.eval (A.rot z) = signK e ∧ E.eval (fun t => A.rot z t * A.rot z t) = 1 := by
  have hh := A.silent_rot L hR hz
  have ht := hh.mean
  rw [avg_sub,avg_const E A.unital] at ht
  have hs := (A.silent_product L hR hz
    (A.toTestMean.sub (A.regular_rot L hz) (A.regular_const _)) hh).mean
  have he : (fun t => (A.rot z t-signK e)*(A.rot z t-signK e)) =
      (fun t => A.rot z t * A.rot z t - 2*signK e*A.rot z t + 1) := by
    funext t
    cases e <;> simp only [signK,↓reduceIte] <;> grind
  rw [he,E.add,avg_sub,E.scale,avg_const E A.unital] at hs
  cases e <;> simp only [signK,↓reduceIte] at hs ht ⊢ <;> grind

include hR in
theorem opposite_zero {f : Bool} {y : K} (hz : Side L e z) (hy : Side L f y)
    (hne : e ≠ f) : E.eval (fun t => bar (A.res z t) * A.res y t) = 0 := by
  let p := cayley (signK e*z)
  have hp : L.re (sq (bar p)) < 1 := by
    rw [show sq (bar p) = sq p by unfold sq; rw [Hermitian.bar_bar]; grind]
    exact signed_cayley L _ (signed_positive L e z hz)
  apply Silent.mean (w := A.w f)
  apply A.toTestMean.resolve L.toReadout hR (A.regular_w f) (A.unit_w f)
    (A.mul (A.conj (A.regular_res L hz)) (A.regular_res L hy)) (bar p) hp
  have he : (fun t => (1+bar p*A.w f t)*(bar (A.res z t)*A.res y t)) =
      (fun t => (1+bar p)*(A.u f t*A.res y t)) := by
    funext t
    have hh : (1+p*A.w e t)*A.res z t = (1+p)*A.u e t := A.resolvent_relation L hz t
    have hu := congrArg bar hh
    simp only [Hermitian.bar_mul,Hermitian.bar_add,Hermitian.bar_one,w,bar_pow,A.opposite hne] at hu
    unfold w
    rw [← Semiring.mul_assoc,hu]
    grind
  rw [he]
  exact (A.silent_res L hR hy).scale _

theorem pointwise_exchange {f : Bool} {y : K} (hz : Side L e z) (hy : Side L f y)
    (t : Θ) : (bar z + y)*(bar (A.res z t)*A.res y t) = bar (A.rot z t) + A.rot y t := by
  have hx := congrArg bar (A.resolve_res L hz t)
  simp only [Hermitian.bar_mul,Hermitian.bar_add,Hermitian.bar_one,A.hq,A.hc] at hx
  have hy' := A.resolve_res L hy t
  have hi : bar z + y = (-A.q t + A.c t*bar z)*(A.c t + A.q t*y) +
      (A.q t+A.c t*y)*(A.c t + -A.q t * bar z) := by
    have := congrArg (fun b => b*(bar z+y)) (A.ht t)
    grind
  simp only [rot,Hermitian.bar_mul,Hermitian.bar_add,A.hq,A.hc]
  rw [hi]
  have := congrArg (fun b => b*((-A.q t+A.c t*bar z)*bar (A.res z t))) hy'
  have := congrArg (fun b => b*((A.q t+A.c t*y)*A.res y t)) hx
  grind

include hR in
theorem cleared_exchange {f : Bool} {y : K} (hz : Side L e z) (hy : Side L f y) :
    (bar z+y)*E.eval (fun t => bar (A.res z t)*A.res y t) = signK e + signK f := by
  rw [← E.scale]
  simp only [A.pointwise_exchange L hz hy,E.add,A.star (A.regular_rot L hz),
    (A.scalar_moments L hR hz).1,(A.scalar_moments L hR hy).1,sign_bar]

end Angles
end
end PPT.Inertia

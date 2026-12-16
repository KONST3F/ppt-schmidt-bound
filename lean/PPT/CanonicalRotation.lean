import PPT.MeasuredPencil

/-!
# Rotation from the pencil resolvent

The denominator at an angular coordinate cannot vanish when the
eigenvalue has nonzero real part. The scalar identities lift under
the same similarity, with no independent matrix rotation hypothesis.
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

variable {K : Type} [Field K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I Θ : Type} {n m v : Nat}


def similar (V W : Matrix n K) (z : Fin n → K) :=
  mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W)

theorem similar_product (V W : Matrix n K) (h : mul (Frame.fin n) W V = eye n K)
    (x y : Fin n → K) :
    mul (Frame.fin n) (similar V W x) (similar V W y) = similar V W (fun i => x i*y i) := by
  have he : mul (Frame.fin n) (diagonal x) (diagonal y) = diagonal (fun i => x i*y i) := by
    funext i j
    rw [diagonal_right]
    unfold diagonal
    grind
  unfold similar
  rw [← mul_assoc_rect _ _ (mul _ V _) V _,diagonal_product _ _ _ h,mul_assoc_rect,
    ← mul_assoc_rect _ _ (diagonal _) (diagonal _) W,he]

theorem similar_linear (V W : Matrix n K) (u v : K) (x y : Fin n → K) :
    add (smul u (similar V W x)) (smul v (similar V W y)) =
      similar V W (fun i => u*x i+v*y i) := by
  have he : diagonal (fun i => u*x i+v*y i) =
      add (smul u (diagonal x)) (smul v (diagonal y)) := by
    funext i j
    unfold diagonal add smul
    grind
  unfold similar
  rw [he,add_mul,mul_add,smul_mul,smul_mul,mul_smul,mul_smul]

theorem similar_one (V W : Matrix n K) (h : mul (Frame.fin n) W V = eye n K) :
    similar V W (fun _ => 1) = eye n K := by
  change mul (Frame.fin n) V (mul (Frame.fin n) (eye n K) W) = _
  rw [eye_left,right_inverse _ _ h]

variable [Hermitian K]

theorem angular_nonzero (L : Coordinates K R) (c q z : K)
    (hc : bar c = c) (hq : bar q = -q) (ht : c*c-q*q = 1)
    (hz : L.re z ≠ 0) : c+q*z ≠ 0 := by
  intro hi
  have he := congrArg bar hi
  simp only [Hermitian.bar_add,Hermitian.bar_mul,Hermitian.bar_zero,hc,hq] at he
  have hs : q*(z+bar z) = 0 := by grind
  have hn : q ≠ 0 := by grind
  have hp := Field.mul_inv_cancel hn
  have hr := congrArg (fun x => x*q⁻¹) hs
  have hu : z+bar z = 0 := by
    have := congrArg (fun a => a*(z+bar z)) hp
    grind
  have hv := congrArg L.re hu
  rw [L.add,L.real_bar,L.zero] at hv
  grind

namespace BalancedInput
variable (H : BalancedInput K R Θ n m)

def rotatedValue (c q : Θ → K) (t : Θ) (i : Fin n) :=
  (q t + c t*H.z i)*H.r t i

def turn (c q : Θ → K) (t : Θ) := similar H.V H.W (H.rotatedValue c q t)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem similar_b (t : Θ) :
    H.B t = similar H.V H.W (fun i => H.z i*H.r t i) := by
  unfold B
  rw [H.leading,H.common]
  exact similar_product _ _ H.inverse H.z (H.r t)

variable [PPT.Finite.Roots R]

theorem resolved (hd : 6 ≤ n) (c q : Θ → K) (hc : ∀ t, bar (c t) = c t)
    (hq : ∀ t, bar (q t) = -q t) (ht : ∀ t, c t*c t-q t*q t = 1)
    (hr : ∀ t i, H.r t i = (c t+q t*H.z i)⁻¹) (t : Θ) (i : Fin n) :
    (c t+q t*H.z i)*H.r t i = 1 := by
  rw [hr]
  have hs := H.sides hd i
  apply Field.mul_inv_cancel
  apply angular_nonzero H.coord _ _ _ (hc t) (hq t) (ht t)
  split at hs <;> grind

theorem canonical_rotation (hd : 6 ≤ n) (c q : Θ → K) (hc : ∀ t, bar (c t) = c t)
    (hq : ∀ t, bar (q t) = -q t) (ht : ∀ t, c t*c t-q t*q t = 1)
    (hr : ∀ t i, H.r t i = (c t+q t*H.z i)⁻¹) :
    H.Rotation (H.turn c q) := by
  intro t
  refine ⟨c t,q t,hc t,hq t,ht t,?_,?_⟩
  · rw [H.similar_b,show H.A t = similar H.V H.W (H.r t) from H.common t,similar_linear,
      ← similar_one _ _ H.inverse]
    apply congrArg (similar H.V H.W)
    funext i
    have := H.resolved hd c q hc hq ht hr t i
    grind
  · rw [H.similar_b,show H.A t = similar H.V H.W (H.r t) from H.common t,similar_linear]
    apply congrArg (similar H.V H.W)
    funext i
    unfold rotatedValue
    grind

theorem resolvent_exclusion (hd : 6 ≤ n) (c q : Θ → K) (hc : ∀ t, bar (c t) = c t)
    (hq : ∀ t, bar (q t) = -q t) (ht : ∀ t, c t*c t-q t*q t = 1)
    (hr : ∀ t i, H.r t i = (c t+q t*H.z i)⁻¹)
    (hv : H.PositiveCosts) (hw : H.TailBound) (hu : H.Measured (H.turn c q)) : False :=
  H.energy_exclusion hd _ (H.canonical_rotation hd c q hc hq ht hr) hv hw hu

end BalancedInput
end
end PPT.Inertia

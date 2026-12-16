import PPT.AngularRotation

/-!
# Measured angular energy and the scalar energy budget

Every term in the remaining analytic bounds is defined by a specific
angular mean. The two discarded terms are recorded explicitly before
using positivity. In particular the main energy inequality is proved
from the rotation, not supplied to the scalar exclusion.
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

/-- A real-part angular mean, normalized by d². -/
def mean (L : Readout K R) (E : Average Θ K) (n : Nat) (f : Θ → K) :=
  (1/(n:R))^2 * L.re (E.eval f)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mean_add (L : Readout K R) (E : Average Θ K) (n : Nat) (f g : Θ → K) :
    mean L E n (fun t => f t + g t) = mean L E n f + mean L E n g := by
  unfold mean
  rw [E.add,L.add,Semiring.left_distrib]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mean_sub (L : Readout K R) (E : Average Θ K) (n : Nat) (f g : Θ → K) :
    mean L E n (fun t => f t - g t) = mean L E n f - mean L E n g := by
  unfold mean
  rw [avg_sub,L.sub]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mean_scale (L : Readout K R) (E : Average Θ K) (n : Nat) (f : Θ → K)
    (x : K) (hx : bar x = x) :
    mean L E n (fun t => x * f t) = L.re x * mean L E n f := by
  unfold mean
  rw [E.scale,L.real_mul _ _ hx]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mean_two (L : Readout K R) (E : Average Θ K) (n : Nat) (f : Θ → K) :
    mean L E n (fun t => 2 * f t) = 2 * mean L E n f := by
  have hh : bar (2:K) = 2 := by rw [show (2:K)=1+1 by grind,Hermitian.bar_add,Hermitian.bar_one]
  rw [mean_scale L E n f 2 hh,L.two]

theorem mean_one (L : Readout K R) (E : Average Θ K) (n : Nat)
    (hun : E.eval (fun _ => 1) = 1) (hd : 6 ≤ n) :
    mean L E n (fun _ => (n:K)*(n:K)) = 1 := by
  have hx := (PPT.Finite.reciprocal (PPT.Finite.six (R := R) hd)).1
  unfold mean
  rw [avg_const _ hun,L.real_mul _ _ (Squares.natural _).real,L.natural]
  have := congrArg (fun t => t^2) hx
  grind

theorem mean_nonneg (L : Readout K R) (E : Average Θ K) (n : Nat)
    (f : Θ → K) (h : Squares (E.eval f)) : 0 ≤ mean L E n f :=
  mul_nonneg sq_nonneg (L.pos _ h.cone)

namespace BalancedInput
variable (H : BalancedInput K R Θ n m)

def B (t : Θ) := mul (Frame.fin n) (H.Y 0) (H.A t)

def X (t : Θ) := tailProducts H.amp H.Y (H.A t)

def derivative (Z : Θ → Matrix n K) :=
  mean H.coord.toReadout H.E n (fun t => coupling (Z t) (Z t)) - 1

def mixed (Z : Θ → Matrix n K) :=
  mean H.coord.toReadout H.E n (fun t => mixedRow (tailPencil m) (H.X t) (Z t))

def rest :=
  mean H.coord.toReadout H.E n (fun t => energyScore (tailPencil m) (weightedTail H.amp H.Y) (H.A t))

def gain (Z : Θ → Matrix n K) :=
  mean H.coord.toReadout H.E n (fun t => traceMass (H.B t) + coupling (Z t) (H.B t))

def costAB := mean H.coord.toReadout H.E n (fun t => coupling (H.A t) (H.B t))

def costTail :=
  mean H.coord.toReadout H.E n (fun t => mixedRow (tailPencil m) (H.X t) (H.B t))

def Rotation (Z : Θ → Matrix n K) := ∀ t, Rotated (H.A t) (H.B t) (Z t)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem head_a :
    mean H.coord.toReadout H.E n (fun t => traceMass (H.A t)) = H.b := by
  have he (t : Θ) : tr (Frame.fin n) (H.A t) = total (List.finRange n) (fun i => 1*H.r t i) := by
    have := identity_response H.V H.W H.inverse (H.r t)
    rw [eye_left] at this
    rw [H.common]
    exact this
  simp only [mean,b,headTrace,response,traceMass,he]

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem head_b :
    mean H.coord.toReadout H.E n (fun t => traceMass (H.B t)) = H.c := by
  have he (t : Θ) : tr (Frame.fin n) (H.B t) = total (List.finRange n) (fun i => H.z i*H.r t i) := by
    rw [B,H.leading,H.common]
    exact response_matrix H.V H.W H.inverse H.z (H.r t)
  simp only [mean,c,headTrace,response,traceMass,he]

/-- The measured excess is the normalized mean square of tr Z whenever
the pointwise angular rotation holds. -/
theorem excess_trace (hd : 6 ≤ n) (Z : Θ → Matrix n K) (h : H.Rotation Z) :
    H.T = mean H.coord.toReadout H.E n (fun t => traceMass (Z t)) := by
  have eq := congrArg (mean H.coord.toReadout H.E n) (funext (fun t => (h t).trace))
  change mean _ _ _ (fun t => traceMass (H.A t)+traceMass (H.B t)) =
    mean _ _ _ (fun t => (n:K)*(n:K)+traceMass (Z t)) at eq
  rw [mean_add,mean_add,H.head_a,H.head_b,mean_one _ _ _ H.positivity.unital hd] at eq
  change H.b+H.c-1 = _
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The non-leading amplitude deficit multiplies an angular mean
without changing its phase. -/
theorem mean_beta (f : Θ → K) :
    mean H.coord.toReadout H.E n (fun t => (1-sq (H.amp 0))*f t) =
      H.β * mean H.coord.toReadout H.E n f := by
  have hw := (Squares.norm (H.amp 0)).real
  have hb : bar (1-sq (H.amp 0)) = 1-sq (H.amp 0) := by rw [bar_sub,Hermitian.bar_one,hw]
  rw [mean_scale _ _ _ _ _ hb,H.coord.toReadout.sub,H.coord.one]
  rfl

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mean_gain (f : Θ → K) :
    mean H.coord.toReadout H.E n (fun t => (1-sq (H.amp 0)*sq (H.amp 0))*f t) =
      (2*H.β-H.β^2) * mean H.coord.toReadout H.E n f := by
  have hw := (Squares.norm (H.amp 0)).real
  have hb : bar (1-sq (H.amp 0)*sq (H.amp 0)) = 1-sq (H.amp 0)*sq (H.amp 0) := by
    rw [bar_sub,Hermitian.bar_one,Hermitian.bar_mul,hw]
  rw [mean_scale _ _ _ _ _ hb,H.coord.toReadout.sub,H.coord.one,H.coord.real_mul _ _ hw]
  unfold β weight
  grind

/-- Exact equality of the measured terms, before discarding the two
nonnegative losses from the leading off-diagonal and mixed blocks. -/
theorem energy_identity (hd : 6 ≤ n) (Z : Θ → Matrix n K) (h : H.Rotation Z) :
    H.U + (2*H.β-H.β^2)*H.gain Z + H.β^2*H.costAB + 2*H.β*H.costTail =
      2 + 2*H.T + H.derivative Z + 2*H.tail + 2*H.mixed Z + H.rest := by
  let w := sq (H.amp 0)
  let s := tailPencil m
  have hp (t : Θ) : energyScore (Frame.fin (m+1)).opt.items (wholePencil H.amp H.Y) (H.A t) +
      (1-w*w)*(traceMass (H.B t) + coupling (Z t) (H.B t)) +
      (1-w)*((1-w)*coupling (H.A t) (H.B t)) +
      2*((1-w)*mixedRow s (H.X t) (H.B t)) =
      2*(traceMass (H.A t)+traceMass (H.B t)) +
      (coupling (Z t) (Z t)-(n:K)*(n:K)) +
      2*(traceScore s (weightedTail H.amp H.Y) (H.A t) + mixedRow s (H.X t) (Z t)) +
      energyScore s (weightedTail H.amp H.Y) (H.A t) := by
    rw [← Semiring.mul_assoc (1-w),← Semiring.mul_assoc 2]
    exact rotated_energy _ _ _ _ (h t)
  have he := congrArg (mean H.coord.toReadout H.E n) (funext hp)
  unfold w at he
  simp only [mean_add,mean_two,mean_sub,H.mean_gain,H.mean_beta,H.head_a,H.head_b,
    mean_one _ _ _ H.positivity.unital hd] at he
  change H.U + (2*H.β-H.β^2)*(_+_) + H.β*(H.β*H.costAB) + 2*(H.β*H.costTail) =
    2*(H.b+H.c) + H.derivative Z + 2*(H.tail+H.mixed Z) + H.rest at he
  unfold gain
  rw [mean_add,H.head_b]
  have ht : H.T = H.b+H.c-1 := rfl
  grind

/-- Positivity is required only on the indicated continuous quadratic
products, not on all functions on the angular sample space. -/
def PositiveCosts : Prop :=
  ∀ X Y : Matrix n K, Squares (H.E.eval (fun t =>
    coupling (mul (Frame.fin n) X (H.A t)) (mul (Frame.fin n) Y (H.A t))))

theorem cost_nonnegative (hp : H.PositiveCosts) : 0 ≤ H.costAB ∧ 0 ≤ H.costTail := by
  constructor
  · have hh := hp (eye n K) (H.Y 0)
    simp only [eye_left] at hh
    exact mean_nonneg _ _ _ _ hh
  · apply mean_nonneg
    unfold mixedRow
    rw [H.E.total_comm]
    exact .sum _ _ (fun i => hp _ _)


/-- The measured head equals the normalized squared norm of the
centered trace when its real mean is d. In the differentiable argument
the centered trace is i times the derivative of tr Z. -/
theorem derivative_centered (hd : 6 ≤ n) (Z : Θ → Matrix n K)
    (hcenter : H.E.eval (fun t => traceSq (Z t)+bar (traceSq (Z t))) = 2*(n:K)) :
    H.derivative Z = mean H.coord.toReadout H.E n (fun t => sq (traceSq (Z t)-(n:K))) := by
  have he (t : Θ) : sq (traceSq (Z t)-(n:K)) = coupling (Z t) (Z t) -
      (n:K)*(traceSq (Z t)+bar (traceSq (Z t))) + (n:K)*(n:K) := by
    change sq (traceSq (Z t)-(n:K)) = sq (traceSq (Z t)) - _ + _
    rw [sq,sq,bar_sub,(Squares.natural _).real]
    grind
  have hh : mean H.coord.toReadout H.E n
      (fun t => (n:K)*(traceSq (Z t)+bar (traceSq (Z t)))) = 2 := by
    have hu := mean_one H.coord.toReadout H.E n H.positivity.unital hd
    unfold mean at hu ⊢
    rw [avg_const _ H.positivity.unital] at hu
    rw [H.E.scale,hcenter,show (n:K)*(2*n) = n*n+n*n by grind,H.coord.add]
    grind
  simp only [he,mean_add,mean_sub,hh,mean_one _ _ _ H.positivity.unital hd]
  unfold derivative
  grind

variable [PPT.Finite.Roots R]

theorem energy_bounds (hd : 6 ≤ n) (Z : Θ → Matrix n K) (h : H.Rotation Z)
    (hv : H.PositiveCosts) {Z₀ C g ω k : R}
    (hh : H.derivative Z ≤ Z₀ + ω*(H.T-H.J))
    (hm : 10*H.mixed Z ≤ 10*H.β*C + k*H.tail)
    (hw : 100*H.rest ≤ 739*H.β^2*(rootMoment H.α)^2)
    (hg : g ≤ (2*H.β-H.β^2)*H.gain Z) :
    PPT.Analytic.EnergyBounds H.β (rootMoment H.α) H.T H.J H.tail H.U Z₀ C g ω k := by
  obtain ⟨h₁,h₂⟩ := H.cost_nonnegative hv
  have he := H.energy_identity hd Z h
  have hβ : 0 ≤ H.β := (leading_scalars H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd
    H.largest H.normalized H.phase H.orientation).1
  have hc := mul_nonneg (sq_nonneg (a := H.β)) h₁
  have ht := mul_nonneg hβ h₂
  exact ⟨H.derivative Z,H.mixed Z,H.rest,by grind,hh,hm,hw⟩

end BalancedInput
end
end PPT.Inertia


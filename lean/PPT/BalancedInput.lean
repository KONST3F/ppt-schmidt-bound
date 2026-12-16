import PPT.LeadingBalance

/-!
# A single normalized matrix interface from dimension six on

This strengthens the earlier pencil interface by proving, rather than
assuming, the complete first-order block. The input coefficient equation
is the one delivered by the Cayley calculation under its harmonic limit
hypotheses. Second-order analytic bounds are still explicit.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
open PPT.Bridge.Harmonics
open PPT.Finite.Roots (root)
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] 
variable {I Θ : Type} {n m v : Nat}

/-- The diagonalization is shared between the leading matrix and the
averaging family. The cleared coefficient equation and cancellation
at opposite signs include the resonant case. -/
structure BalancedInput (K : Type) (R : Type u) (Θ : Type)
    [Field K] [Hermitian K] [Field R] [LE R] [LT R] (n m : Nat) where
  coord : Coordinates K R
  eigenvalue : EigenvalueExists K
  amp : Fin (m+1) → K
  Y : Fin (m+1) → Matrix n K
  ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (amp i) (Y i))))
  disk : DiskTest Y
  largest : ∀ i, weight coord.toReadout amp i ≤ weight coord.toReadout amp 0
  normalized : PPT.Analytic.total (List.finRange (m+1)) (weight coord.toReadout amp) = 1
  phase : coord.im (traceSq (Y 0)) = 0
  orientation : 0 ≤ coord.re (traceSq (Y 0))
  V : Matrix n K
  W : Matrix n K
  E : Average Θ K
  A : Θ → Matrix n K
  r : Θ → Fin n → K
  positivity : MomentPos E A
  common : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W)
  z : Fin n → K
  inverse : mul (Frame.fin n) W V = eye n K
  leading : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W)
  cleared : ∀ i j, (bar (z i)+z j)*PPT.Bridge.Exchange.coefficient E r i j =
      signK (positiveSide (coord.re (z i))) + signK (positiveSide (coord.re (z j)))
  cancel : ∀ i j, positiveSide (coord.re (z i)) ≠ positiveSide (coord.re (z j)) →
      PPT.Bridge.Exchange.coefficient E r i j = 0

namespace BalancedInput
variable (H : BalancedInput K R Θ n m)

def β := 1 - weight H.coord.toReadout H.amp 0
def α := 1 - defect H.coord (H.Y 0)
def side (i : Fin n) := positiveSide (H.coord.re (H.z i))
def b := headTrace H.coord.toReadout H.E H.r (fun _ => 1)
def c := headTrace H.coord.toReadout H.E H.r H.z
def T := excess H.coord.toReadout H.E H.r H.z
def tail := tailTrace H.coord.toReadout H.E H.A H.amp H.Y
def J := ((plusCount H.side:R)-(minusCount H.side:R))^2*(1/(n:R))^2
def P := measuredTrace H.coord.toReadout H.E H.A (Frame.fin (m+1)).opt.items
  (wholePencil H.amp H.Y)
def U := measuredEnergy H.coord.toReadout H.E H.A (Frame.fin (m+1)).opt.items
  (wholePencil H.amp H.Y)

variable [PPT.Finite.Roots R]

theorem sides (hd : 6 ≤ n) :
    ∀ i, if H.side i then 0 < H.coord.re (H.z i) else H.coord.re (H.z i) < 0 :=
  (split_of_diagonalization H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
    H.normalized H.phase H.orientation H.V H.W H.z H.inverse H.leading).1

theorem symmetry (hd : 6 ≤ n) :
    ∀ i j, PPT.Bridge.Exchange.coefficient H.E H.r j i =
      bar (PPT.Bridge.Exchange.coefficient H.E H.r i j) :=
  balanced_symmetry H.coord H.side H.z _ (H.sides hd) H.cleared H.cancel

theorem first_order (hd : 6 ≤ n) :
    H.J ≤ H.T ∧ 0 ≤ H.tail ∧ H.b+H.c = 1+H.T ∧ H.c ≤ H.b ∧
      H.P = H.b+(1-H.β)*H.c+H.tail :=
  first_angular_data H.coord H.amp H.Y H.E H.V H.W H.A H.r H.z H.inverse H.leading H.common
    H.side H.positivity (H.sides hd) H.cleared H.cancel hd H.disk

/-- Required second-order estimates for dimensions 6–31. Both tests
use the measurements from this same family. -/
def FiniteUpper : Prop :=
  let D := (n:R)
  let δ := defect H.coord (H.Y 0)
  let g := PPT.Finite.saving D H.β (root H.α)
  let M := PPT.Finite.traceBudget (n:R) H.β δ
  ∀ v : Nat, v ≤ n → v%2 = n%2 → ((plusCount H.side:R)-(minusCount H.side:R))^2 = (v:R)^2 →
    let Z := PPT.Finite.majorantHead D (PPT.Finite.count n v) H.β δ
    ∃ C : R, PPT.Analytic.EnergyBounds H.β (rootMoment H.α) H.T H.J H.tail H.U
        Z C g (PPT.Finite.weight D H.β) 17 ∧
      PPT.Finite.MixedEstimates n v H.β δ (realTrace H.coord (H.Y 0)) M C

/-- Required second-order estimates for dimensions at least 32. -/
def LargeUpper : Prop :=
  let ξ := 1/(n:R)
  let μ := traceMagnitude H.coord (H.Y 0)
  let r := imTrace H.coord (H.Y 0) ξ
  ∃ Z C : R, PPT.Analytic.EnergyBounds H.β (rootMoment H.α) H.T H.J H.tail H.U Z C 0 0 0 ∧
    (PPT.Analytic.Head ξ H.α (rootMoment H.α) Z ∨ PPT.Analytic.ModeData ξ H.α Z) ∧
    PPT.Analytic.Mixed ξ H.α (root H.α) (rootMoment H.α) μ r C

theorem finite_angular (hd : 6 ≤ n) (hu : H.FiniteUpper) :
    AngularInput H.coord H.amp H.Y H.E H.A H.side := by
  obtain ⟨hT,hH,hbc,hle,htr⟩ := H.first_order hd
  intro v hv hpar he
  obtain ⟨C,hE,hm⟩ := hu v hv hpar he
  have hj : H.J = ((v:R)/(n:R))^2 := by
    unfold J
    rw [he,Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind
  rw [hj] at hT hE
  exact ⟨C,⟨H.T,H.tail,H.b,H.c,hT,hH,hbc,hle,htr,hE⟩,hm⟩

theorem large_angular (hd : 6 ≤ n) (hu : H.LargeUpper) :
    LargeAngularInput H.coord H.amp H.Y H.E H.A H.side := by
  obtain ⟨hT,hH,hbc,hle,htr⟩ := H.first_order hd
  obtain ⟨Z,C,hE,hh,hm⟩ := hu
  exact ⟨H.T,H.tail,H.b,H.c,Z,C,hT,hH,hbc,hle,htr,hE,hh,hm⟩

theorem finite_exclusion (hd : 6 ≤ n) (hd' : n ≤ 31) (hu : H.FiniteUpper) : False :=
  finite_matrix_exclusion H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
    H.normalized H.phase H.orientation hd' H.V H.W H.z H.inverse H.leading
    H.E H.A H.r H.positivity H.common (H.symmetry hd) H.cancel (H.finite_angular hd hu)

theorem large_exclusion (hd : 32 ≤ n) (hu : H.LargeUpper) : False :=
  large_matrix_exclusion H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
    H.normalized H.phase H.orientation H.V H.W H.E H.A H.r H.side H.positivity
    H.common (H.symmetry (by omega)) H.cancel (H.large_angular (by omega) hu)

/-- The single remaining analytic interface for either branch. -/
def Upper : Prop := if n ≤ 31 then H.FiniteUpper else H.LargeUpper

theorem exclusion (hd : 6 ≤ n) (hu : H.Upper) : False := by
  unfold Upper at hu
  split at hu
  · exact H.finite_exclusion hd (by omega) hu
  · exact H.large_exclusion (by omega) hu

end BalancedInput
end
end PPT.Inertia


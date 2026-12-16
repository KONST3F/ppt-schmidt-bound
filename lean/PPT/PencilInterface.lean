import PPT.MatrixLarge

/-!
# Remaining obligations for the normalized matrix argument

The two interfaces enumerate exactly what remains to be constructed
from a counterexample in dimensions 6–31 and at least 32. The conclusion
is conditional on these inputs. In particular, no compactness, generic
perturbation, angular integration, or analytic energy theorem is asserted
by merely giving these structures.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
open PPT.Finite.Roots (root nn)
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [PPT.Finite.Roots R]
variable {I Θ : Type} {n m v : Nat}

/-- Matrix, coordinate and averaging data common to both branches. The
first matrix is already normalized to I. The Yᵢ are pencil coordinates
before the amplitudes aᵢ are applied. -/
structure MatrixInput (K : Type) (R : Type u) (Θ : Type)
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
  symmetry : ∀ i j, PPT.Bridge.Exchange.coefficient E r j i =
      bar (PPT.Bridge.Exchange.coefficient E r i j)

/-- In finite dimensions the leading diagonalization must determine
the half-plane split used to calculate the angular data. The angular
bounds refer to the actual PPT matrix and the same averaging functional. -/
structure FiniteInput (K : Type) (R : Type u) (Θ : Type)
    [Field K] [Hermitian K] [Field R] [LE R] [LT R] [PPT.Finite.Roots R]
    (n m : Nat) extends MatrixInput K R Θ n m where
  z : Fin n → K
  inverse : mul (Frame.fin n) W V = eye n K
  leading : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W)
  cancel : ∀ i j, positiveSide (coord.re (z i)) ≠ positiveSide (coord.re (z j)) →
      PPT.Bridge.Exchange.coefficient E r i j = 0
  angular : AngularInput coord amp Y E A (fun i => positiveSide (coord.re (z i)))

/-- The large argument needs a common diagonal presentation of the
angular matrices and the split on those coordinates. A diagonalization
of the leading matrix itself is not part of this interface. -/
structure LargeInput (K : Type) (R : Type u) (Θ : Type)
    [Field K] [Hermitian K] [Field R] [LE R] [LT R] [PPT.Finite.Roots R]
    (n m : Nat) extends MatrixInput K R Θ n m where
  split : Fin n → Bool
  cancel : ∀ i j, split i ≠ split j → PPT.Bridge.Exchange.coefficient E r i j = 0
  angular : LargeAngularInput coord amp Y E A split

theorem finite_input_exclusion (hd : 6 ≤ n) (hd' : n ≤ 31)
    (H : FiniteInput K R Θ n m) : False :=
  finite_matrix_exclusion H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
    H.normalized H.phase H.orientation hd' H.V H.W H.z H.inverse H.leading
    H.E H.A H.r H.positivity H.common H.symmetry H.cancel H.angular

theorem large_input_exclusion (hd : 32 ≤ n) (H : LargeInput K R Θ n m) : False :=
  large_matrix_exclusion H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
    H.normalized H.phase H.orientation H.V H.W H.E H.A H.r H.split H.positivity
    H.common H.symmetry H.cancel H.angular

end
end PPT.Inertia


import PPT.AngularMoments

/-!
# Constructing the measured pencil from angular data

Positivity of the tested exchange averages, the angular costs and
the algebraic coefficient formulas all follow from a single mean
on a regular test algebra. The resolvents and the rotated pencil are
constructed from the same diagonalization of the leading matrix.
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

namespace TestMean
variable (M : TestMean E)

def MatrixTest (A : Θ → Matrix n K) : Prop :=
  ∀ i j, M.regular (fun t => A t i j)

theorem const_matrix (X : Matrix n K) :
    M.MatrixTest (fun _ => X) := fun _ _ => M.regular_const _

theorem product {A B : Θ → Matrix n K} (ha : M.MatrixTest A) (hb : M.MatrixTest B) :
    M.MatrixTest (fun t => PPT.Trace.mul (Frame.fin n) (A t) (B t)) := by
  intro i j
  exact M.sum (List.finRange n) (fun t k => A t i k * B t k j) (fun k => M.mul (ha i k) (hb k j))

theorem diagonalized (V W : Matrix n K) (z : Θ → Fin n → K)
    (hz : ∀ i, M.regular (fun t => z t i)) : M.MatrixTest (fun t => similar V W (z t)) := by
  apply M.product (M.const_matrix V)
  apply M.product _ (M.const_matrix W)
  intro i j
  by_cases e : i = j
  · simp only [diagonal,ite_eq_left e]; exact hz i
  · simp only [diagonal,ite_eq_right e]; exact M.regular_const _

theorem trace {A : Θ → Matrix n K} (ha : M.MatrixTest A) :
    M.regular (fun t => tr (Frame.fin n) (A t)) :=
  M.sum (List.finRange n) (fun t i => A t i i) (fun i => ha i i)

theorem observable_test {A : Θ → Matrix n K} (ha : M.MatrixTest A) (f g : Pair n → K) :
    M.regular (observable A f g) := by
  have he (i j : Pair n) : M.regular (fun t => exchange (A t) i j) :=
    M.mul (M.conj (ha j.2 i.1)) (ha i.2 j.1)
  apply M.sum (frame n).items (fun t i => bar (f i) * total (frame n).items
    (fun j => exchange (A t) i j * g j))
  intro i
  apply M.mul (M.regular_const _)
  exact M.sum (frame n).items (fun t j => exchange (A t) i j * g j)
    (fun j => M.mul (he i j) (M.regular_const _))

theorem moments {A : Θ → Matrix n K} (ha : M.MatrixTest A) : MomentPos E A :=
  ⟨M.unital,fun X => M.positive (M.trace (M.product (M.const_matrix X) ha)),
    fun f g => M.positive (M.sub (M.observable_test ha f g) (M.regular_const _))⟩

theorem costs {A : Θ → Matrix n K} (ha : M.MatrixTest A) (X Y : Matrix n K) :
    Squares (E.eval (fun t => coupling (PPT.Trace.mul (Frame.fin n) X (A t)) (PPT.Trace.mul (Frame.fin n) Y (A t)))) :=
  M.positive (M.trace (M.product (M.product (M.const_matrix X) ha) (M.product (M.const_matrix Y) ha)))

end TestMean

namespace BalancedInput
variable [PPT.Finite.Roots R] (H : BalancedInput K R Θ n m) (A : Angles H.E)
  (hR : Arch R) (hd : 6 ≤ n) (hr : ∀ t i, H.r t i = (A.c t + A.q t*H.z i)⁻¹)

include hd hr in
theorem angular_test : A.toTestMean.MatrixTest H.A := by
  rw [funext H.common]
  apply A.toTestMean.diagonalized H.V H.W H.r
  intro i
  simp only [hr]
  exact A.regular_res H.coord (H.sides hd i)

include hd hr in
theorem angular_costs : H.PositiveCosts := A.toTestMean.costs (H.angular_test A hd hr)

include hd hr hR in
theorem angle_moments :
    (∀ i, H.E.eval (fun t => H.rotatedValue A.c A.q t i) = signK (H.side i)) ∧
    (∀ i, H.E.eval (fun t => H.rotatedValue A.c A.q t i * H.rotatedValue A.c A.q t i) = 1) := by
  have eq (t : Θ) (i : Fin n) : H.rotatedValue A.c A.q t i = A.rot (H.z i) t := by
    unfold rotatedValue Angles.rot Angles.res
    rw [hr]
  simp only [eq]
  exact ⟨fun i => (A.scalar_moments H.coord hR (H.sides hd i)).1,
         fun i => (A.scalar_moments H.coord hR (H.sides hd i)).2⟩

include hd hr in
theorem rotated_test : A.toTestMean.MatrixTest (H.turn A.c A.q) := by
  apply A.toTestMean.diagonalized H.V H.W (H.rotatedValue A.c A.q)
  intro i
  simp only [rotatedValue,hr]
  exact A.regular_rot H.coord (H.sides hd i)

include hd hr hR in
theorem centered_moment :
    H.E.eval (fun t => traceSq (H.turn A.c A.q t)) = (n:K) := by
  have he (t : Θ) : traceSq (H.turn A.c A.q t) =
       total (List.finRange n) (fun i => H.rotatedValue A.c A.q t i * H.rotatedValue A.c A.q t i) :=
    response_matrix H.V H.W H.inverse _ _
  simp only [he,H.E.total_comm,(H.angle_moments A hR hd hr).2]
  simpa only [tr,Frame.fin,eye,ite_true] using tr_eye n K

include hd hr hR in
theorem angular_centered :
    H.derivative (H.turn A.c A.q) = mean H.coord.toReadout H.E n
      (fun t => sq (traceSq (H.turn A.c A.q t) - (n:K))) := by
  have hu := H.rotated_test A hd hr
  have hh : A.regular (fun t => traceSq (H.turn A.c A.q t)) :=
    A.toTestMean.trace (A.toTestMean.product hu hu)
  apply H.derivative_centered hd
  rw [H.E.add,A.star hh,H.centered_moment A hR hd hr,(Squares.natural _).real]
  grind

include hd hr in
theorem angle_exclusion (hw : H.TailBound) (hu : H.Measured (H.turn A.c A.q)) : False :=
  H.resolvent_exclusion hd A.c A.q A.hc A.hq A.ht hr (H.angular_costs A hd hr) hw hu


end BalancedInput

/-- A normalized, diagonalized pencil and an angular test mean suffice.
The constructor does not take a precomputed resolvent, an exchange
coefficient, a spectral count or a convergence hypothesis. -/
def from_angles [PPT.Finite.Roots R] (L : Coordinates K R) (hR : Arch R)
    (alg : EigenvalueExists K) (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0)))
    (V W : Matrix n K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W))
    (A : Angles E) : BalancedInput K R Θ n m :=
  let e := fun i => positiveSide (L.re (z i))
  have hsides : ∀ i, Angles.Side L (e i) (z i) :=
    (split_of_diagonalization L alg a Y ppt disk hd hw hs hphase hreal
        V W z h hdiag).1
  let r := fun t i => A.res (z i) t
  let X := fun t => similar V W (r t)
  have ht : A.toTestMean.MatrixTest X :=
    A.toTestMean.diagonalized V W r (fun i => A.regular_res L (hsides i))
  ⟨L,alg,a,Y,ppt,disk,hw,hs,hphase,hreal,V,W,E,X,r,A.toTestMean.moments ht,
    fun _ => rfl,z,h,hdiag,
    fun i j => A.cleared_exchange L hR (hsides i) (hsides j),
    fun i j => A.opposite_zero L hR (hsides i) (hsides j)⟩

end
end PPT.Inertia

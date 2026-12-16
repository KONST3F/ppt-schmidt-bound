import PPT.MatchedSplit
import PPT.Finite.Spectral

/-!
# Finite exclusion for the normalized matrix pencil

The first moment, scalar domain and averaged pressure are obtained from
the same matrix pencil and sign split. What is still supplied: the
leading diagonal presentation, a compatible angular average, the
angular identities and energy bounds, and the analytic mixed estimates.
This is not a reduction from an arbitrary state.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
open PPT.Finite.Roots (root)
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [PPT.Finite.Roots R]
variable {I Θ : Type} {n m v : Nat}

/-- Analytic data without an assumed pressure, second spectral list,
projection, tangent inequality or row contraction. -/
def Angular (n v : Nat) (β δ C P U : R) : Prop :=
  let D := (n:R)
  let j := ((v:R)/D)^2
  let Z := PPT.Finite.majorantHead D (PPT.Finite.count n v) β δ
  let g := PPT.Finite.saving D β (root (1-δ))
  ∃ T H b c : R, j ≤ T ∧ 0 ≤ H ∧ b+c = 1+T ∧ c ≤ b ∧ P = b+(1-β)*c+H ∧
    PPT.Analytic.EnergyBounds β (root (PPT.Finite.moment (1-δ) (root (1-δ))))
      T j H U Z C g (PPT.Finite.weight D β) 17

def measuredTrace (L : Readout K R) (E : Average Θ K) (A : Θ → Matrix n K)
    (s : List I) (X : I → Matrix n K) :=
  (1/(n:R))^2 * L.re (E.eval (fun t => traceScore s X (A t)))

def measuredEnergy (L : Readout K R) (E : Average Θ K) (A : Θ → Matrix n K)
    (s : List I) (X : I → Matrix n K) :=
  (1/(n:R))^2 * L.re (E.eval (fun t => energyScore s X (A t)))

theorem angular_to_pressure (L : Readout K R) (E : Average Θ K) (V W : Matrix n K)
    (A : Θ → Matrix n K) (r : Θ → Fin n → K) (e : Fin n → Bool)
    (hn : 0 < n) (hE : MomentPos E A)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (hc : ∀ i j, PPT.Bridge.Exchange.coefficient E r j i =
      bar (PPT.Bridge.Exchange.coefficient E r i j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0)
    (s : List I) (X : I → Matrix n K) (ppt : IsPPT (density s X))
    {β δ C : R} (hd : 6 ≤ n)
    (hv : ((plusCount e:R)-(minusCount e:R))^2 = (v:R)^2)
    (hp : Angular n v β δ C (measuredTrace L E A s X) (measuredEnergy L E A s X)) :
    PPT.Finite.SpectralPressure n v β δ C := by
  obtain ⟨T,H,b,c,hT,hH,hbc,hle,htr,hEnergy⟩ := hp
  have hx := (PPT.Finite.reciprocal (PPT.Finite.six (R := R) hd)).1
  have hj : ((plusCount e:R)-(minusCount e:R))^2*(1/(n:R))^2 = ((v:R)/(n:R))^2 := by
    rw [hv,Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind
  exact ⟨T,H,measuredTrace L E A s X,measuredEnergy L E A s X,hT,hH,
    pressure_list L E V W A r e hn hE hA hc hz s X ppt hx hj hbc hle htr,hEnergy⟩

/-- Apply the exact box certificate after discharging the two separate
pressure obligations. -/
theorem finite_from_pressure (s : PPT.Finite.Controls R n v) {C : R}
    (hd : 6 ≤ n) (hd' : n ≤ 31) (hv : v ≤ n) (hpar : v%2 = n%2)
    (hp : PPT.Finite.SpectralPressure n v s.β s.δ C)
    (hm : PPT.Finite.MixedEstimates n v s.β s.δ s.x s.m C) : False := by
  obtain ⟨hdet,hfirst,hsecond⟩ := hm
  have hr := PPT.Finite.spectral_room s hd hp
  refine PPT.Finite.finite_dimension_exclusion hd hd' hv hpar ⟨s,le_trans hr hdet,?_,?_⟩
  · intro a ρ ha ha1 hρ hc
    exact le_trans (mul_le_mul_of_nonneg_right hr sq_nonneg) (hfirst a ρ ha ha1 hρ hc)
  · intro hd6 hv0 a k Q ρ ha ha1 hk hQ hρ hth hmr
    exact le_trans (mul_le_mul_of_nonneg_right hr sq_nonneg)
      (hsecond hd6 hv0 a k Q ρ ha ha1 hk hQ hρ hth hmr)

/-- Analytic estimates to be supplied for the genuine angular transform.
The index is constrained by the *same* half-plane split as in the
matrix estimate, using the normalized real and imaginary trace data. -/
def AngularInput (L : Coordinates K R) (a : Fin (m+1) → K)
    (Y : Fin (m+1) → Matrix n K) (E : Average Θ K) (A : Θ → Matrix n K)
    (e : Fin n → Bool) : Prop :=
  let β := 1 - weight L.toReadout a 0
  let δ := defect L (Y 0)
  let s := (Frame.fin (m+1)).opt.items
  let X := attach (eye n K) (fun i => smul (a i) (Y i))
  ∀ v : Nat, v ≤ n → v%2 = n%2 → ((plusCount e:R)-(minusCount e:R))^2 = (v:R)^2 →
    ∃ C : R, Angular n v β δ C (measuredTrace L.toReadout E A s X)
        (measuredEnergy L.toReadout E A s X) ∧
      PPT.Finite.MixedEstimates n v β δ (realTrace L (Y 0)) (PPT.Finite.traceBudget (n:R) β δ) C

/-- Dimensions six through thirty-one. The angular assumptions are
explicit; PPT and a disk test alone do not discharge them here. -/
theorem finite_matrix_exclusion (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0)))
    (hd' : n ≤ 31) (V W : Matrix n K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W))
    (E : Average Θ K) (A : Θ → Matrix n K) (r : Θ → Fin n → K) (hE : MomentPos E A)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (hc : ∀ i j, PPT.Bridge.Exchange.coefficient E r j i =
      bar (PPT.Bridge.Exchange.coefficient E r i j))
    (hz : ∀ i j, positiveSide (L.re (z i)) ≠ positiveSide (L.re (z j)) →
      PPT.Bridge.Exchange.coefficient E r i j = 0)
    (hb : AngularInput L a Y E A (fun i => positiveSide (L.re (z i)))) : False := by
  obtain ⟨_,v,hv,hpar,hindex,s,hβ,hδ,hx,hm⟩ := split_of_diagonalization L alg a Y ppt disk hd
    hw hs hphase hreal V W z h hdiag
  obtain ⟨C,hangular,hmix⟩ := hb v hv hpar hindex
  apply finite_from_pressure s (C := C) hd hd' hv hpar
  · rw [hβ,hδ]
    exact angular_to_pressure L.toReadout E V W A r (fun i => positiveSide (L.re (z i)))
      (by omega) hE hA hc hz _ _ ppt hd hindex hangular
  · rw [hm,hβ,hδ,hx]
    exact hmix

end
end PPT.Inertia


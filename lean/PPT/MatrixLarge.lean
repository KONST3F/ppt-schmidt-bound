import PPT.MatrixExclusion
import PPT.Analytic

/-!
# Large-dimensional scalar cutoff for a normalized matrix pencil

The head and mixed analytic estimates and the identities on the angular
moments remain explicit. All trace budgets, weights, unit-disk data,
defect and pressure estimates are produced from the matrix hypotheses.
No spectrum list for the averaged PPT operator is required.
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

def traceMagnitude (L : Coordinates K R) (D : Matrix n K) :=
  root ((1/(n:R))^2 * L.re (sq (tr (Frame.fin n) D)))

/-- The nonnegative square root of the common energy multiplier. -/
def rootMoment (α : R) := root (PPT.Finite.moment α (root α))

theorem rootMoment_spec {α : R} (ha : 0 < α) :
    0 ≤ rootMoment α ∧ 2*α*root α*(rootMoment α)^2 = 1+α := by
  have hs := nn α
  have hs' := PPT.Finite.Roots.sq α (by grind)
  have ht : 0 < root α := by
    by_cases h : root α = 0
    · rw [h] at hs'; grind
    · grind
  have hp := mul_pos (mul_pos (show (0:R) < 2 by grind) ha) ht
  have hm := PPT.Finite.pos_div (show 0 < 1+α by grind) hp
  refine ⟨nn _,?_⟩
  unfold rootMoment PPT.Finite.moment
  rw [PPT.Finite.Roots.sq _ (show 0 ≤ (1+α)/(2*α*root α) by grind)]
  have he := Field.div_mul_cancel (x := 1+α) (show 2*α*root α ≠ 0 by grind)
  grind

/-- All scalar inputs needed for the cutoff before the angular
calculation. The upper bound on the defect also justifies the
nonzero denominator in the definition of the moment. -/
theorem leading_scalars (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0))) :
    let ξ := 1/(n:R)
    let c := PPT.Finite.ratio (n:R)
    let β := 1 - weight L.toReadout a 0
    let α := 1-defect L (Y 0)
    let μ := traceMagnitude L (Y 0)
    let r := imTrace L (Y 0) ξ
    0 ≤ β ∧ c ≤ 1-β ∧ c ≤ (1-β)^2+β^2 ∧ 0 < α ∧ α ≤ 1 ∧ 0 ≤ μ ∧
    2*c*(1-β)*μ^2 ≤ PPT.Analytic.surplus ξ c β α ∧
    0 ≤ r ∧ 2*r^2 ≤ (1-α)*ξ := by
  let β := 1 - weight L.toReadout a 0
  let ξ := 1 / (n:R)
  have hD := PPT.Finite.six (R := R) hd
  obtain ⟨hx,hξ,_,hc,_⟩ := PPT.Finite.reciprocal hD
  have hr : PPT.Finite.ratio (n:R)*((n:R)+1) = (n:R)-1 :=
    Field.div_mul_cancel (show (n:R)+1 ≠ 0 by grind)
  have h₀ : weight L.toReadout a 0 = 1-β := by unfold β; grind
  have hb : PPT.Analytic.total ((List.finRange m).map Fin.succ) (weight L.toReadout a) = β := by
    rw [List.finRange_succ,PPT.Analytic.total_cons] at hs
    grind
  have ht := PPT.Finite.Roots.sq (ξ^2 * L.re (sq (tr (Frame.fin n) (Y 0))))
    (mul_nonneg sq_nonneg (L.pos _ (Hermitian.cone_norm _)))
  have hp : PPT.Finite.WeightedPencil ξ (PPT.Finite.ratio (n:R)) β (1-defect L (Y 0))
      (traceMagnitude L (Y 0)) :=
    leading_estimates L.toReadout alg a Y ppt disk hx hξ hr (by grind) ht hw h₀ hb
      (leading_entry L _ hphase hx)
  obtain ⟨_,_,_,_,_,hL,_⟩ := signed_disk L alg Y disk 0 hx
  obtain ⟨ha',hi,_⟩ := PPT.Analytic.disk_bounds hξ hL
  have hδ : defect L (Y 0) ≤ (n:R) := by unfold defect; grind
  obtain ⟨_,hu,_⟩ := PPT.Finite.scalar_controls hD hδ hp
  have ht0 := PPT.Finite.pos_div (show (0:R) < 1 by grind) (show (0:R) < 3*n by grind)
  obtain ⟨hβ,hmax,hmass,htrace⟩ := PPT.Finite.finite_pencil_bounds (by grind) hp
  exact ⟨hβ,hmax,hmass,by grind,ha',nn _,htrace,
    mul_nonneg (by grind) (magnitude_laws _).1,hi⟩

/-- Analytic inputs used only for the large-dimensional cutoff.
The count, traces and second moment use the specified matrices and
the specified average, not independently supplied numerical values. -/
def LargeAngularInput (L : Coordinates K R) (a : Fin (m+1) → K)
    (Y : Fin (m+1) → Matrix n K) (E : Average Θ K) (A : Θ → Matrix n K)
    (e : Fin n → Bool) : Prop :=
  let ξ := 1/(n:R)
  let α := 1-defect L (Y 0)
  let β := 1 - weight L.toReadout a 0
  let μ := traceMagnitude L (Y 0)
  let r := imTrace L (Y 0) ξ
  let s := (Frame.fin (m+1)).opt.items
  let X := attach (eye n K) (fun i => smul (a i) (Y i))
  let j := ((plusCount e:R)-(minusCount e:R))^2*ξ^2
  ∃ T H b c Z C : R, j ≤ T ∧ 0 ≤ H ∧ b+c = 1+T ∧ c ≤ b ∧
    measuredTrace L.toReadout E A s X = b+(1-β)*c+H ∧
    PPT.Analytic.EnergyBounds β (rootMoment α) T j H
      (measuredEnergy L.toReadout E A s X) Z C 0 0 0 ∧
    (PPT.Analytic.Head ξ α (rootMoment α) Z ∨ PPT.Analytic.ModeData ξ α Z) ∧
    PPT.Analytic.Mixed ξ α (root α) (rootMoment α) μ r C

/-- Dimensions at least thirty-two. Unlike the finite case, the
trace budget does not require the signed count of the leading matrix.
The relevant split for the average is supplied directly. -/
theorem large_matrix_exclusion (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 32 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0)))
    (V W : Matrix n K) (E : Average Θ K) (A : Θ → Matrix n K)
    (r : Θ → Fin n → K) (e : Fin n → Bool) (hE : MomentPos E A)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (hc : ∀ i j, PPT.Bridge.Exchange.coefficient E r j i =
      bar (PPT.Bridge.Exchange.coefficient E r i j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0)
    (hb : LargeAngularInput L a Y E A e) : False := by
  let ξ := 1/(n:R)
  let α := 1-defect L (Y 0)
  let β := 1 - weight L.toReadout a 0
  let μ := traceMagnitude L (Y 0)
  let r₀ := imTrace L (Y 0) ξ
  let j := ((plusCount e:R)-(minusCount e:R))^2*ξ^2
  have hd6 : 6 ≤ n := by omega
  have hD := PPT.Finite.six (R := R) hd6
  obtain ⟨hdx,hξ,_,_,hc'⟩ := PPT.Finite.reciprocal hD
  obtain ⟨hβ,hmax,hmass,ha,ha1,hμ,ht,hr,hi⟩ :=
    leading_scalars L alg a Y ppt disk hd6 hw hs hphase hreal
  obtain ⟨hm0,hm⟩ := rootMoment_spec ha
  obtain ⟨T,H,b,c,Z,C,hT,hH,hbc,hle,htr,hEnergy,hhead,hmix⟩ := hb
  have hS := pressure_list L.toReadout E V W A r e (by omega) hE hA hc hz _ _ ppt
    (β := β) (H := H) (j := j) hdx rfl hbc hle htr
  have hj : 0 ≤ j := mul_nonneg sq_nonneg sq_nonneg
  have h32 : 32*ξ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le 32 n hd) (show 0 ≤ ξ by
      unfold ξ; grind)
    unfold ξ at *
    grind
  have h31 := PPT.Analytic.weight_bound hξ h32 hc' hβ hmax hmass
  have hp := PPT.Analytic.raw_pressure hβ (by grind) hj hT hH hξ hS hEnergy
  exact PPT.Analytic.large_dimension_exclusion hd
    ⟨ξ,PPT.Finite.ratio (n:R),β,α,μ,r₀,root α,rootMoment α,1+T+H,0,Z,C,
      hdx,hξ,hc',hβ,hmax,hmass,le_of_lt ha,ha1,hμ,ht,hr,hi,nn _,
      PPT.Finite.Roots.sq _ (le_of_lt ha),hm0,hm,by grind,by grind,hhead,hmix,by grind⟩

end
end PPT.Inertia


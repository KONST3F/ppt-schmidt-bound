import PPT.Finite.GainCayley
import PPT.CanonicalRotation

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Gain of the canonical matrix rotation

The projected row is evaluated using just the first two moments of
each rotated eigenvalue. The gain then follows without estimating a
Fourier remainder or assuming a scalar gain bound.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics
open Roots (root)
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {n m : Nat}

theorem projection_scale {D β t a M : R} (hD : 6 ≤ D) (ht : 0 ≤ t)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (ha : D-skew t ≤ a) (hm : a^2 ≤ M) :
    saving D β t ≤ (2*β-β^2)*((1/D)^2*M) := by
  obtain ⟨hd,hx,_⟩ := reciprocal hD
  have hk : skew t*(1+t)=1-t := Field.div_mul_cancel (show 1+t≠0 by grind)
  have he : skew t ≤ 1 := by rw [← mul_le_mul_iff_of_pos_right (show 0<1+t by grind)]; grind
  have hna : 0 ≤ D-skew t := by grind
  have hsq := mul_le_mul_of_nonneg_left ha hna
  have hs := mul_le_mul_of_nonneg_right ha (show 0 ≤ a by grind)
  have hl := mul_le_mul_of_nonneg_left (show (D-skew t)^2 ≤ M by grind)
    (sq_nonneg (a := 1/D))
  have hl' : 1-skew t/D = (1/D)*(D-skew t) := by
    have hu := Field.div_mul_cancel (x := skew t) (show D≠0 by grind)
    have hu' := congrArg (fun y => y*(1/D)) hu
    have hv := congrArg (fun y => (skew t/D)*y) hd
    grind
  have heq : (1-skew t/D)^2 = (1/D)^2*(D-skew t)^2 := by rw [hl']; grind
  have hpos := mul_nonneg hb (show 0 ≤ 2-β by grind)
  unfold saving
  rw [heq,show β*β = β^2 by grind]
  exact mul_le_mul_of_nonneg_left hl (by grind)

variable (H : BalancedInput K R Θ n m) (c q : Θ → K)

def traceB (t : Θ) := tr (Frame.fin n) (H.B t)

def traceZB (t : Θ) := tr (Frame.fin n) (mul (Frame.fin n) (H.turn c q t) (H.B t))

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem projected_trace (t : Θ) :
    projected (c t) (q t) (traceB H t) (traceZB H c q t) =
      PPT.total (List.finRange n) (fun i =>
        projected (c t) (q t) (H.z i*H.r t i) (H.rotatedValue c q t i*(H.z i*H.r t i))) := by
  unfold projected traceB traceZB BalancedInput.turn
  rw [← tr_smul,← tr_smul,← tr_add,H.similar_b,similar_product _ _ H.inverse,
    similar_linear]
  unfold similar
  rw [conjugate_trace _ _ _ H.inverse,sigma_total]

variable [Roots R]

theorem projected_response (hd : 6 ≤ n)
    (hc : ∀ t, bar (c t)=c t) (hq : ∀ t, bar (q t)= -q t)
    (ht : ∀ t, c t*c t-q t*q t=1)
    (hr : ∀ t i, H.r t i=(c t+q t*H.z i)⁻¹)
    (hfirst : ∀ i, H.E.eval (fun t => H.rotatedValue c q t i)=signK (H.side i))
    (hsecond : ∀ i, H.E.eval (fun t => H.rotatedValue c q t i*H.rotatedValue c q t i)=1) :
    H.E.eval (fun t => projected (c t) (q t) (traceB H t) (traceZB H c q t)) =
      PPT.total (List.finRange n) (fun i => 1-cayley (signK (H.side i)*H.z i)) := by
  simp only [projected_trace,H.E.total_comm]
  apply congrArg (PPT.total _)
  funext i
  have he : signK (K := K) (H.side i)*signK (H.side i)=1 := by
    cases H.side i <;> simp only [signK,ite_true,Bool.false_eq_true,ite_false] <;> grind
  exact projected_mean H.E H.positivity.unital (H.z i) _ he
    (signed_den H.coord _ (signed_positive H.coord _ _ (H.sides hd i)))
    c q (fun t => H.r t i) (fun t => H.rotatedValue c q t i)
    (fun t => H.resolved hd c q hc hq ht hr t i) (fun _ => rfl) (hfirst i) (hsecond i)

theorem measured_gain (hd : 6 ≤ n)
    (hc : ∀ t, bar (c t)=c t) (hq : ∀ t, bar (q t)= -q t)
    (ht : ∀ t, c t*c t-q t*q t=1)
    (hr : ∀ t i, H.r t i=(c t+q t*H.z i)⁻¹)
    (hfirst : ∀ i, H.E.eval (fun t => H.rotatedValue c q t i)=signK (H.side i))
    (hsecond : ∀ i, H.E.eval (fun t => H.rotatedValue c q t i*H.rotatedValue c q t i)=1)
    (hp : ProjectionTests H.E c q (traceB H) (traceZB H c q)) :
    GainTest H (H.turn c q) := by
  have hs := projected_square H.coord H.E H.positivity.unital c q _ _ hc hq ht hp
  rw [projected_response H c q hd hc hq ht hr hfirst hsecond] at hs
  have hb : 0 ≤ H.β :=
    (leading_scalars H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
      H.normalized H.phase H.orientation).1
  have hb' : H.β ≤ 1 := by
    have h : 0 ≤ PPT.Inertia.weight H.coord.toReadout H.amp 0 :=
      H.coord.pos _ (Hermitian.cone_norm _)
    unfold BalancedInput.β
    grind
  exact projection_scale (six hd) (Roots.nn _) hb hb' (projection_defect H hd) hs


/-- The measured exclusion, with the gain input replaced by two scalar
moments per eigenvalue and explicit positivity tests of the projected row. -/
theorem finite_canonical_exclusion (hd : 6 ≤ n) (hd' : n ≤ 31) (hcoord : Complete H.coord)
    (hc : ∀ t, bar (c t)=c t) (hq : ∀ t, bar (q t)= -q t)
    (ht : ∀ t, c t*c t-q t*q t=1)
    (hr : ∀ t i, H.r t i=(c t+q t*H.z i)⁻¹)
    (hfirst : ∀ i, H.E.eval (fun t => H.rotatedValue c q t i)=signK (H.side i))
    (hsecond : ∀ i, H.E.eval (fun t => H.rotatedValue c q t i*H.rotatedValue c q t i)=1)
    (hp : ProjectionTests H.E c q (traceB H) (traceZB H c q))
    (hcost : H.PositiveCosts) (hh : HeadTest H (H.turn c q)) (hw : RestTest H)
    (hdet : DeterminantTest H (H.mixed (H.turn c q) - 17/10*H.tail))
    (hm : TailTest H (H.turn c q)) : False :=
  finite_measured_exclusion H hd hd' hcoord (H.turn c q)
    (H.canonical_rotation hd c q hc hq ht hr) hcost hh
    (measured_gain H c q hd hc hq ht hr hfirst hsecond hp) hw hdet hm

end Phase

end
end PPT.Finite

import PPT.AveragePressure
import PPT.RealPencil

/-!
# An effective spectral list from the averaged matrix inequality

The scalar pressure API only uses the length of its list, a lower bound
on its sum and an upper bound on the sum of its squares. Given the
averaged matrix inequality, a *constant* list meets all three conditions.
It is an effective list, not a claim about the actual eigenvalues.
No second spectral theorem is needed for this passage.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace Std
open PPT.Singular (Matrix)
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
noncomputable section

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I Θ : Type} {n : Nat}

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem repeated_total (k : Nat) (a : R) (f : R → R) :
    PPT.Analytic.total (List.replicate k a) f = (k:R) * f a := by
  induction k with
  | zero => rw [Semiring.natCast_zero,Semiring.zero_mul]; rfl
  | succ k ih => rw [List.replicate_succ,PPT.Analytic.total_cons,ih,Semiring.natCast_succ]; grind

/-- An arithmetic substitute for the list of positive eigenvalues:
all entries equal the average trace divided by the allowed count. -/
theorem effective_spectrum (k : Nat) (hk : 0 < k)
    {ξ β j T H p u b c : R}
    (hcount : 4*(k:R)*ξ^2 = 1+j+2*ξ)
    (hpress : p^2 ≤ (k:R)*u)
    (hs : b+c = 1+T) (horder : c ≤ b) (htr : ξ^2*p = b+(1-β)*c+H) :
    PPT.Analytic.Spectrum ξ β j T H (ξ^2*p) (ξ^2*u) := by
  have hp := pos_natCast_of_pos (R := R) k hk
  let a := p/(k:R)
  have he : a*(k:R)=p := Field.div_mul_cancel (by grind)
  have hsq : (k:R)*a^2 ≤ u := by
    apply PPT.Analytic.cancel_pos hp
    have := congrArg (fun z => z^2) he
    grind
  refine ⟨List.replicate k a,b,c,by rw [List.length_replicate]; exact hcount,
    ?_,?_,hs,horder,htr⟩
  · rw [repeated_total]
    change ξ^2*p ≤ ξ^2*((k:R)*a)
    rw [show (k:R)*a = p by grind]
    grind
  · rw [repeated_total]
    exact mul_le_mul_of_nonneg_left hsq sq_nonneg

theorem real_averaged_pressure (L : Readout K R) (E : Average Θ K) (V W : Matrix n K)
    (A : Θ → Matrix n K) (r : Θ → Fin n → K) (e : Fin n → Bool)
    (hn : 0 < n) (hE : MomentPos E A)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (hc : ∀ i j, PPT.Bridge.Exchange.coefficient E r j i =
      bar (PPT.Bridge.Exchange.coefficient E r i j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0)
    (s : List I) (X : I → Matrix n K) (ppt : IsPPT (density s X)) :
    (L.re (E.eval (fun t => traceScore s X (A t))))^2 ≤
      ((n+(samePairs e).length:Nat):R) * L.re (E.eval (fun t => energyScore s X (A t))) := by
  have ht : Squares (E.eval (fun t => traceScore s X (A t))) := by
    unfold traceScore
    rw [E.total_comm]
    exact .sum _ _ (fun i => hE.first (X i))
  have hs := L.pos _ (ppt_averaged_pressure E V W A r e hn hE hA hc hz s X ppt).cone
  rw [L.sub,L.real_mul _ _ (Squares.natural _).real,L.natural,L.real_mul _ _ ht.real] at hs
  grind

/-- Connect the ordinary PPT matrix inequality to the scalar pressure
argument. The univariate angular identities remain explicit inputs. -/
theorem pressure_list (L : Readout K R) (E : Average Θ K) (V W : Matrix n K)
    (A : Θ → Matrix n K) (r : Θ → Fin n → K) (e : Fin n → Bool)
    (hn : 0 < n) (hE : MomentPos E A)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (hc : ∀ i j, PPT.Bridge.Exchange.coefficient E r j i =
      bar (PPT.Bridge.Exchange.coefficient E r i j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0)
    (s : List I) (X : I → Matrix n K) (ppt : IsPPT (density s X))
    {ξ β j T H b c : R} (hξ : (n:R)*ξ = 1)
    (hj : ((plusCount e : R)-(minusCount e : R))^2*ξ^2 = j)
    (hs : b+c = 1+T) (horder : c ≤ b)
    (htr : ξ^2 * L.re (E.eval (fun t => traceScore s X (A t))) = b+(1-β)*c+H) :
    PPT.Analytic.Spectrum ξ β j T H
      (ξ^2 * L.re (E.eval (fun t => traceScore s X (A t))))
      (ξ^2 * L.re (E.eval (fun t => energyScore s X (A t)))) := by
  have hcount := normalized_pair_count e hξ
  rw [hj] at hcount
  exact effective_spectrum (n+(samePairs e).length) (by omega) hcount
    (real_averaged_pressure L E V W A r e hn hE hA hc hz s X ppt) hs horder htr

end
end PPT.Inertia


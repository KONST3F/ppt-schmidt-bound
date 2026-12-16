import PPT.PencilInterface
import PPT.CoefficientBalance

/-!
# Trace decomposition and lower bounds from exchange coefficients

The trace budget, the tail and the two leading trace terms all refer
to the same ensemble and angular average. The lower bound for T here
uses only a coefficient balance; no integral is silently constructed.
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

def weightedTail (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) (i : Fin (m+1)) :=
  smul (a i) (Y i)

def wholePencil (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) :=
  attach (eye n K) (weightedTail a Y)

def tailPencil (m : Nat) := (List.finRange m).map Fin.succ

def headTrace (L : Readout K R) (E : Average Θ K) (r : Θ → Fin n → K) (x : Fin n → K) :=
  (1/(n:R))^2 * L.re (response E r x)

def tailTrace (L : Readout K R) (E : Average Θ K) (A : Θ → Matrix n K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) :=
  measuredTrace L E A (tailPencil m) (weightedTail a Y)

def excess (L : Readout K R) (E : Average Θ K) (r : Θ → Fin n → K) (z : Fin n → K) :=
  headTrace L E r (fun _ => 1) + headTrace L E r z - 1

omit [Hermitian K] in
theorem identity_response (V W : Matrix n K) (h : mul (Frame.fin n) W V = eye n K)
    (r : Fin n → K) :
    tr (Frame.fin n) (mul (Frame.fin n) (eye n K)
      (mul (Frame.fin n) V (mul (Frame.fin n) (diagonal r) W))) =
      total (List.finRange n) (fun i => 1*r i) := by
  rw [eye_left,conjugate_trace _ _ _ h,sigma_total]
  simp only [Semiring.one_mul]

theorem expand_whole (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) (A : Matrix n K) :
    traceScore (Frame.fin (m+1)).opt.items (wholePencil a Y) A =
      sq (tr (Frame.fin n) (mul (Frame.fin n) (eye n K) A)) +
      (sq (a 0) * sq (tr (Frame.fin n) (mul (Frame.fin n) (Y 0) A)) +
       traceScore (tailPencil m) (weightedTail a Y) A) := by
  let f := fun i => sq (tr (Frame.fin n) (mul (Frame.fin n) (wholePencil a Y i) A))
  change f none + total ((List.finRange (m+1)).map some) f = _
  rw [total_map,List.finRange_succ]
  change f none + (sq (tr (Frame.fin n) (mul (Frame.fin n) (smul (a 0) (Y 0)) A)) +
    traceScore (tailPencil m) (weightedTail a Y) A) = _
  rw [smul_mul,tr_smul,sq_mul]
  rfl

theorem measure_leading (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) (E : Average Θ K) (V W : Matrix n K) (A : Θ → Matrix n K)
    (r : Θ → Fin n → K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W))
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W)) :
    E.eval (fun t => traceScore (Frame.fin (m+1)).opt.items (wholePencil a Y) (A t)) =
      response E r (fun _ => 1) +
        (sq (a 0)*response E r z +
          E.eval (fun t => traceScore (tailPencil m) (weightedTail a Y) (A t))) := by
  simp only [expand_whole,E.add,E.scale]
  simp only [hdiag,hA,identity_response V W h,response_matrix V W h,response]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem trace_decomposition (L : Readout K R) (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (E : Average Θ K) (V W : Matrix n K) (A : Θ → Matrix n K)
    (r : Θ → Fin n → K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W))
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W)) :
    measuredTrace L E A (Frame.fin (m+1)).opt.items (wholePencil a Y) =
      headTrace L E r (fun _ => 1) + weight L a 0 * headTrace L E r z + tailTrace L E A a Y := by
  unfold tailTrace measuredTrace headTrace weight
  rw [measure_leading a Y E V W A r z h hdiag hA,L.add,L.add,L.real_mul _ _ (Squares.norm _).real]
  grind

theorem tail_positive (L : Readout K R) (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (E : Average Θ K) (A : Θ → Matrix n K) (hE : MomentPos E A) :
    0 ≤ tailTrace L E A a Y := by
  have ht : Squares (E.eval (fun t => traceScore (tailPencil m) (weightedTail a Y) (A t))) := by
    unfold traceScore
    rw [E.total_comm]
    exact .sum _ _ (fun i => hE.first _)
  exact mul_nonneg sq_nonneg (L.pos _ ht.cone)

theorem normalized_balance (L : Coordinates K R) (E : Average Θ K)
    (V W : Matrix n K) (A : Θ → Matrix n K) (r : Θ → Fin n → K)
    (hE : MomentPos E A) (h : mul (Frame.fin n) W V = eye n K)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (e : Fin n → Bool) (z : Fin n → K) (hd : 6 ≤ n)
    (hc : ∀ i j, (bar (z i)+z j)*PPT.Bridge.Exchange.coefficient E r i j =
      signK (e i) + signK (e j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0) :
    ((plusCount e:R)-(minusCount e:R))^2*(1/(n:R))^2 ≤ excess L.toReadout E r z := by
  have hh := real_response_balance L E V W A r hE h hA e z hc hz
  have ht := mul_le_mul_of_nonneg_right hh (sq_nonneg (a := 1/(n:R)))
  have hx := (PPT.Finite.reciprocal (PPT.Finite.six (R := R) hd)).1
  have norm (d a : R) (hda : d*a = 1) : d^2*a^2 = 1 := by
    have := congrArg (fun t => t^2) hda
    grind
  have move (d u x p q : R) (hh : (d+u)*x ≤ (p+q)*x) (hdx : d*x = 1) :
      u*x ≤ x*p+x*q-1 := by grind
  exact move _ _ _ _ _ ht (norm _ _ hx)

/-- All first-order scalar inputs arise simultaneously from the cleared
exchange formula and the opposite-side zero test. -/
theorem first_angular_data (L : Coordinates K R) (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (E : Average Θ K) (V W : Matrix n K) (A : Θ → Matrix n K)
    (r : Θ → Fin n → K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W))
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (e : Fin n → Bool) (hE : MomentPos E A)
    (hside : ∀ i, if e i then 0 < L.re (z i) else L.re (z i) < 0)
    (hc : ∀ i j, (bar (z i)+z j)*PPT.Bridge.Exchange.coefficient E r i j =
      signK (e i) + signK (e j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0)
    (hd : 6 ≤ n) (disk : DiskTest Y) :
    let b := headTrace L.toReadout E r (fun _ => 1)
    let c := headTrace L.toReadout E r z
    let T := excess L.toReadout E r z
    let H := tailTrace L.toReadout E A a Y
    let β := 1 - weight L.toReadout a 0
    ((plusCount e:R)-(minusCount e:R))^2*(1/(n:R))^2 ≤ T ∧
    0 ≤ H ∧ b+c = 1+T ∧ c ≤ b ∧
    measuredTrace L.toReadout E A (Frame.fin (m+1)).opt.items (wholePencil a Y) =
      b + (1-β)*c + H := by
  obtain ⟨he,_,_⟩ := diagonal_data _ V W z h hdiag
  have hu := fun i => unit_disk Y disk 0 (z i) (he i)
  have ho := response_order L E r e z hside hu hc hz
  refine ⟨normalized_balance L E V W A r hE h hA e z hd hc hz,tail_positive _ _ _ _ _ hE,
    ?_,mul_le_mul_of_nonneg_left ho sq_nonneg,?_⟩
  · unfold excess
    grind
  · rw [trace_decomposition L.toReadout a Y E V W A r z h hdiag hA]
    grind

end
end PPT.Inertia


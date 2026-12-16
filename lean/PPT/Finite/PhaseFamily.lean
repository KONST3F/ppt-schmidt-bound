import PPT.Finite.PhaseRealize

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Tail matrices and the two-parameter disk test

Tail coefficients have zero leading entry and squared norm at most one.
The sum with the leading coefficient is therefore orthogonal, in the
sense required by the original disk test.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
variable {K : Type} [Field K] [Hermitian K] {I : Type} {n m : Nat}

def Tail (L : Coordinates K R) (Y : Fin (m+1) → Matrix n K) (B : Matrix n K) : Prop :=
  ∃ w : Fin (m+1) → K, w 0=0 ∧ L.re (normSq (List.finRange (m+1)) w) ≤ 1 ∧
    B=combination (List.finRange (m+1)) Y w

omit [Hermitian K] in
theorem scaled_combination (A : List I) (Y : I → Matrix n K) (w : I → K) (r : K) :
    combination A Y (fun i => r*w i) = smul r (combination A Y w) := by
  funext i j
  simp only [combination,terms,smul,Semiring.mul_assoc,PPT.total_left]

theorem orthogonal_sum (w : Fin (m+1) → K) (hw : w 0=0) (r : K) :
    normSq (List.finRange (m+1)) (fun i => spike 0 1 i+r*w i) =
      1+sq r*normSq (List.finRange (m+1)) w := by
  have he (i : Fin (m+1)) : sq (spike 0 1 i+r*w i) = sq (spike 0 1 i)+sq r*sq (w i) := by
    by_cases h : i=0
    · subst i; rw [hw,sq_zero,Semiring.mul_zero,Semiring.add_zero,Semiring.mul_zero,Semiring.add_zero]
    · have h' : (0 : Fin (m+1)) ≠ i := Ne.symm h
      rw [spike,ite_eq_right h',Semiring.zero_mul,AddCommMonoid.zero_add,sq_mul,sq_zero,AddCommMonoid.zero_add]
  unfold normSq
  simp only [he,PPT.total_add,PPT.total_left]
  have hs := normSq_spike (0 : Fin (m+1)) (1:K)
  unfold normSq at hs
  rw [hs,show sq (1:K)=1 by unfold sq; rw [Hermitian.bar_one,Semiring.one_mul]]

theorem tail_matrix (L : Coordinates K R) (Y : Fin (m+1) → Matrix n K)
    (i : Fin (m+1)) (hi : i ∈ (List.finRange m).map Fin.succ) : Tail L Y (Y i) := by
  have h0 : i ≠ 0 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Fin.succ_ne_zero _
  refine ⟨spike i 1,?_,?_,(pencil_at_spike Y i).symm⟩
  · rw [spike,ite_eq_right h0,Semiring.zero_mul]
  · rw [normSq_spike,sq,Hermitian.bar_one,Semiring.one_mul,L.toReadout.one]
    grind

theorem Tail.disk {L : Coordinates K R} {Y : Fin (m+1) → Matrix n K}
    {B : Matrix n K} (h : Tail L Y B) (disk : DiskTest Y) (r z : K)
    (hz : HasEigenvalue (add (Y 0) (smul r B)) z) :
    L.re (sq z) ≤ 1+L.re (sq r) := by
  obtain ⟨w,hw,hn,rfl⟩ := h
  have he : HasEigenvalue
      (combination (List.finRange (m+1)) Y (fun i => spike 0 1 i+r*w i)) z := by
    rw [combination_add,pencil_at_spike,scaled_combination]
    exact hz
  have hh := L.pos _ (disk _ z he)
  rw [orthogonal_sum w hw,L.toReadout.sub,L.add,L.toReadout.one,
    L.real_mul _ _ (Squares.norm r).real] at hh
  have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L.re (sq r) from L.pos _ (Hermitian.cone_norm r))
  grind

theorem Tail.scaled_disk {L : Coordinates K R} {Y : Fin (m+1) → Matrix n K}
    {B : Matrix n K} (h : Tail L Y B) (disk : DiskTest Y) (r z : K)
    (hz : HasEigenvalue (smul r B) z) :
    L.re (sq z) ≤ L.re (sq r) := by
  obtain ⟨w,_,hn,rfl⟩ := h
  rw [← scaled_combination] at hz
  have hh := L.pos _ (disk _ z hz)
  have he : normSq (List.finRange (m+1)) (fun i => r*w i) =
      sq r*normSq (List.finRange (m+1)) w := by
    simp only [normSq,sq_mul,PPT.total_left]
  rw [he,L.toReadout.sub,L.real_mul _ _ (Squares.norm r).real] at hh
  have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L.re (sq r) from L.pos _ (Hermitian.cone_norm r))
  grind


def center (D B : Matrix n K) := tr (Frame.fin n) (mul (Frame.fin n) D B)

omit [Hermitian K] in
theorem center_combination (D : Matrix n K) (Y : Fin m → Matrix n K) (w : Fin m → K) :
    center D (combination (List.finRange m) Y w) =
      PPT.total (List.finRange m) (fun i => w i*center D (Y i)) := by
  unfold center combination
  rw [mul_terms_right,tr_terms]
  apply congrArg (PPT.total _)
  funext i
  change tr (Frame.fin n) (mul (Frame.fin n) D (smul (w i) (Y i))) = _
  rw [mul_smul,tr_smul]

/-- Every sample on the padded list is a genuine pencil tail matrix
after discarding the zero column; all trace-pairing observations are realized by
that same matrix. -/
theorem observed_matrix (L : Coordinates K R) (h : Complete L)
    (Y : Fin (m+1) → Matrix n K) (a : List (C R))
    (ha : unitVector ((List.finRange m).map Fin.succ) a) :
    ∃ B, Tail L Y B ∧
      read L (tr (Frame.fin n) B) =
        observation ((List.finRange m).map Fin.succ) a (traceValue L Y) ∧
      ∀ D, read L (center D B) =
        observation ((List.finRange m).map Fin.succ) a (fun i => read L (center D (Y i))) := by
  have hn := List.nodup_finRange (m+1)
  rw [List.finRange_succ,List.nodup_cons] at hn
  obtain ⟨w,h0,hw,hf⟩ := realize_unit L h _ hn.2 a ha
  have hz := h0 0 hn.1
  let A := List.finRange (m+1)
  refine ⟨combination A Y w,⟨w,hz,?_,rfl⟩,?_,?_⟩
  · rw [List.finRange_succ]
    change L.re (sq (w 0)+_) ≤ 1
    rw [hz,sq_zero,AddCommMonoid.zero_add]
    exact hw
  · unfold A
    rw [trace_combination,List.finRange_succ]
    change read L (w 0*tr (Frame.fin n) (Y 0)+_) = _
    rw [hz,Semiring.zero_mul,AddCommMonoid.zero_add]
    exact hf (fun i => tr (Frame.fin n) (Y i))
  · intro D
    unfold A
    rw [center_combination,List.finRange_succ]
    change read L (w 0*center D (Y 0)+_) = _
    rw [hz,Semiring.zero_mul,AddCommMonoid.zero_add]
    exact hf (fun i => center D (Y i))

end Phase

end
end PPT.Finite

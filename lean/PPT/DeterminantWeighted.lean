import PPT.AngularMode

/-!
# Weighted aggregation of angular determinant bounds

These lemmas put a bound for one normalized matrix or one pair of
normalized matrices back into the original weighted ensemble. No
positivity of the angular mean on arbitrary functions is assumed.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open Lean.Grind.OrderedRing
open PPT.Bridge.Exchange
attribute [local instance] Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I Θ : Type} {n m : Nat}

namespace TestMean

/-- Order-preservation restricted to the regular test algebra. -/
def Pointwise {E : Average Θ K} (M : TestMean E) (L : Readout K R) : Prop :=
  ∀ (f : Θ → K), M.regular f → (∀ t, 0 ≤ L.re (f t)) → 0 ≤ L.re (E.eval f)

theorem Pointwise.mono {E : Average Θ K} {M : TestMean E} {L : Readout K R}
    (h : M.Pointwise L) {f g : Θ → K} (hf : M.regular f) (hg : M.regular g)
    (hfg : ∀ t, L.re (f t) ≤ L.re (g t)) : L.re (E.eval f) ≤ L.re (E.eval g) := by
  have hh (t : Θ) : 0 ≤ L.re (g t-f t) := by rw [L.sub]; have := hfg t; grind
  have := h _ (M.sub hg hf) hh
  rw [avg_sub,L.sub] at this
  grind

theorem coupling_test {E : Average Θ K} (M : TestMean E)
    {A B : Θ → Matrix n K} (ha : M.MatrixTest A) (hb : M.MatrixTest B) :
    M.regular (fun t => coupling (A t) (B t)) := by
  have he := M.trace (M.product ha hb)
  exact M.mul he (M.conj he)

end TestMean

namespace BalancedInput

variable (H : BalancedInput K R Θ n m)

def wt (i : Fin (m+1)) := weight H.coord.toReadout H.amp i

def unweighted (t : Θ) (i : Fin (m+1)) :=
  mul (Frame.fin n) (H.Y i) (H.A t)

def tailPair (i j : Fin (m+1)) :=
  mean H.coord.toReadout H.E n (fun t => coupling (H.unweighted t i) (H.unweighted t j))

def mixedPair (Z : Θ → Matrix n K) (i : Fin (m+1)) :=
  mean H.coord.toReadout H.E n (fun t => coupling (Z t) (H.unweighted t i))

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem wt_nonneg (i : Fin (m+1)) : 0 ≤ H.wt i :=
  H.coord.pos _ (Hermitian.cone_norm _)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem wt_sum : PPT.Analytic.total (tailPencil m) H.wt = H.β := by
  have hh := H.normalized
  rw [List.finRange_succ,PPT.Analytic.total_cons] at hh
  unfold β wt tailPencil
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mean_total (s : List I) (f : Θ → I → K) :
    mean H.coord.toReadout H.E n (fun t => total s (f t)) =
      PPT.Analytic.total s (fun i => mean H.coord.toReadout H.E n (fun t => f t i)) := by
  unfold mean
  rw [H.E.total_comm,H.coord.toReadout.total_real,PPT.Analytic.total_scale]

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem rest_weighted :
    H.rest = PPT.Analytic.total (tailPencil m) (fun i =>
      PPT.Analytic.total (tailPencil m) (fun j => H.wt i * H.wt j * H.tailPair i j)) := by
  have eq (t : Θ) (i j : Fin (m+1)) :
      coupling (H.X t i) (H.X t j) =
       sq (H.amp i)*sq (H.amp j)*coupling (H.unweighted t i) (H.unweighted t j) := by
    unfold X tailProducts weightedTail unweighted
    rw [smul_mul,smul_mul,coupled_scale]
  unfold rest
  change mean H.coord.toReadout H.E n
    (fun t => total (tailPencil m) (fun i => total (tailPencil m)
      (fun j => coupling (H.X t i) (H.X t j)))) = _
  simp only [eq,H.mean_total]
  unfold tailPair wt weight
  apply congrArg (PPT.Analytic.total _)
  funext i
  apply congrArg (PPT.Analytic.total _)
  funext j
  have bi := (Squares.norm (H.amp i)).real
  have bj := (Squares.norm (H.amp j)).real
  have hb : bar (sq (H.amp i)*sq (H.amp j)) = sq (H.amp i)*sq (H.amp j) := by
    rw [Hermitian.bar_mul,bi,bj]
  rw [mean_scale _ _ _ _ _ hb,H.coord.toReadout.real_mul _ _ bi]

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mixed_weighted (Z : Θ → Matrix n K) :
    H.mixed Z = PPT.Analytic.total (tailPencil m) (fun i => H.wt i * H.mixedPair Z i) := by
  unfold mixed mixedRow
  rw [H.mean_total]
  apply congrArg (PPT.Analytic.total _)
  funext i
  have eq (t : Θ) :
      coupling (Z t) (H.X t i) = sq (H.amp i) * coupling (Z t) (H.unweighted t i) := by
    unfold X tailProducts weightedTail unweighted
    rw [smul_mul,coupling_comm (Z t),coupled_left,coupling_comm]
  simp only [eq,mean_scale _ _ _ _ _ (Squares.norm (H.amp i)).real]
  rfl

theorem rest_bound_of_each {U : R}
    (h : ∀ i ∈ tailPencil m, ∀ j ∈ tailPencil m, H.tailPair i j ≤ U) :
    H.rest ≤ H.β^2 * U := by
  rw [H.rest_weighted]
  have hsum : PPT.Analytic.total (tailPencil m)
    (fun i => PPT.Analytic.total (tailPencil m) (fun j => H.wt i * H.wt j * U)) =
      H.β^2*U := by
    have eq (i : Fin (m+1)) : PPT.Analytic.total (tailPencil m)
        (fun j => H.wt i * H.wt j * U) = H.wt i * H.β * U := by
      rw [PPT.Analytic.total_scale_right,PPT.Analytic.total_scale,H.wt_sum]
    simp only [eq,PPT.Analytic.total_scale_right,H.wt_sum]
    grind
  rw [← hsum]
  apply PPT.Analytic.total_mono
  intro i hi
  apply PPT.Analytic.total_mono
  intro j hj
  exact mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (H.wt_nonneg _) (H.wt_nonneg _))

theorem mixed_bound_of_each (Z : Θ → Matrix n K) {C : R}
    (h : ∀ i ∈ tailPencil m, H.mixedPair Z i ≤ C) :
    H.mixed Z ≤ H.β * C := by
  rw [H.mixed_weighted,← H.wt_sum,← PPT.Analytic.total_scale_right]
  exact PPT.Analytic.total_mono _ (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (H.wt_nonneg _))

variable [PPT.Finite.Roots R]

theorem tailBound_of_each
    (h : ∀ i ∈ tailPencil m, ∀ j ∈ tailPencil m,
      100*H.tailPair i j ≤ 739*(rootMoment H.α)^2) : H.TailBound := by
  have hu : ∀ i ∈ tailPencil m, ∀ j ∈ tailPencil m,
      H.tailPair i j ≤ 739*(rootMoment H.α)^2/100 := by
    intro i hi j hj
    have hp : (100:R) ≠ 0 := by grind
    apply PPT.Analytic.cancel_pos (show (0:R) < 100 by grind)
    rw [show (100:R)*(739*(rootMoment H.α)^2/100) = 739*(rootMoment H.α)^2 by
      rw [CommRing.mul_comm (100:R),Field.div_mul_cancel hp]]
    exact h i hi j hj
  have hh := mul_le_mul_of_nonneg_left (H.rest_bound_of_each hu) (show (0:R) ≤ 100 by grind)
  have he : (100:R)*(H.β^2*(739*(rootMoment H.α)^2/100)) =
      739*H.β^2*(rootMoment H.α)^2 := by
    rw [show (100:R)*(H.β^2*(739*(rootMoment H.α)^2/100)) =
        H.β^2*((739*(rootMoment H.α)^2/100)*100) by grind,
      Field.div_mul_cancel (show (100:R) ≠ 0 by grind)]
    grind
  rw [he] at hh
  exact hh

theorem rawMixed_of_each (Z : Θ → Matrix n K) (C : R)
    (h : ∀ i ∈ tailPencil m, H.mixedPair Z i ≤ C)
    (hs : PPT.Analytic.Mixed (1/(n:R)) H.α (PPT.Finite.Roots.root H.α)
      (rootMoment H.α) (traceMagnitude H.coord (H.Y 0))
        (imTrace H.coord (H.Y 0) (1/(n:R))) C) :
    H.RawMixed Z :=
  ⟨C,H.mixed_bound_of_each Z h,hs⟩

/-- From a pointwise determinant bound and one common inverse
determinant moment, derive the pencil's full measured tail bound. -/
theorem tailBound_of_pointwise (hd : 6 ≤ n) (M : TestMean H.E)
    (hord : M.Pointwise H.coord.toReadout) (ha : M.MatrixTest H.A) (f : Θ → K)
    (hf : M.regular f)
    (hmoment : H.coord.re (H.E.eval (fun t => sq (f t))) ≤ (rootMoment H.α)^2)
    (hcost : ∀ i ∈ tailPencil m, ∀ j ∈ tailPencil m, ∀ t,
      100*H.coord.re (coupling (H.unweighted t i) (H.unweighted t j)) ≤
        739*(n:R)^2*H.coord.re (sq (f t))) : H.TailBound := by
  apply H.tailBound_of_each
  intro i hi j hj
  let L := H.coord.toReadout
  let ρ := fun t => coupling (H.unweighted t i) (H.unweighted t j)
  let a := (100:Nat)
  let b := 739*n*n
  have hρ : M.regular ρ :=
    M.coupling_test (M.product (M.const_matrix (H.Y i)) ha)
      (M.product (M.const_matrix (H.Y j)) ha)
  have he : ∀ t, L.re ((a:K)*ρ t) ≤ L.re ((b:K)*sq (f t)) := by
    intro t
    rw [L.real_mul _ _ (Squares.natural a).real,L.real_mul _ _ (Squares.natural b).real,
      L.natural,L.natural]
    have := hcost i hi j hj t
    simp only [a,b,Semiring.natCast_mul,Semiring.natCast_eq_ofNat 100,Semiring.natCast_eq_ofNat 739]
    change 100*L.re (ρ t) ≤ 739*(n:R)*(n:R)*L.re (sq (f t))
    grind
  have h := hord.mono (M.mul (M.regular_const (a:K)) hρ)
    (M.mul (M.regular_const (b:K)) (M.mul hf (M.conj hf))) he
  rw [H.E.scale,H.E.scale,L.real_mul _ _ (Squares.natural a).real,
    L.real_mul _ _ (Squares.natural b).real,L.natural,L.natural] at h
  simp only [a,b,Semiring.natCast_mul,Semiring.natCast_eq_ofNat 100,Semiring.natCast_eq_ofNat 739] at h
  have hx := (PPT.Finite.reciprocal (PPT.Finite.six (R:=R) hd)).1
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (a := 1/(n:R)))
  have heq : ((1/(n:R))^2)*739*(n:R)*(n:R) = 739 := by
    have := congrArg (fun x : R => x^2) hx
    grind
  let y := L.re (H.E.eval (fun t => sq (f t)))
  have eq₁ : (1/(n:R))^2 * (739*(n:R)*(n:R)*y) = 739*y := by
    calc
      _ = ((1/(n:R))^2*739*(n:R)*(n:R))*y := by grind
      _ = _ := by rw [heq]
  change ((1/(n:R))^2)*(100*L.re (H.E.eval ρ)) ≤
    ((1/(n:R))^2)*(739*(n:R)*(n:R)*y) at hh
  rw [eq₁] at hh
  have hlast : 739*y ≤ 739*(rootMoment H.α)^2 :=
    mul_le_mul_of_nonneg_left hmoment (show (0:R) ≤ 739 by grind)
  unfold tailPair mean
  change 100*((1/(n:R))^2*L.re (H.E.eval ρ)) ≤ 739*(rootMoment H.α)^2
  rw [show 100*((1/(n:R))^2*L.re (H.E.eval ρ)) =
    ((1/(n:R))^2)*(100*L.re (H.E.eval ρ)) by grind]
  exact le_trans hh hlast

end BalancedInput

end
end PPT.Inertia


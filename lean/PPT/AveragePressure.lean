import PPT.WeightedPressure

/-!
# Averaging the squared norm and the second pressure estimate

The average is linear and unital. Positivity is required only on the
particular first-moment squares and centered exchange squares below,
not on arbitrary functions of a continuous angular variable. A finite
weighted average satisfies these hypotheses by construction.

No diagonalization of the sandwiched matrix or spectral hypotheses
on its moments enter the proof. A common diagonal presentation of
the original resolvents and the zero opposite-side coefficients are
still inputs.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace
open PPT.Singular (Matrix)
open PPT.Bridge.ResolventForm PPT.Bridge.ResolventCount PPT.Bridge.Exchange
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {A Θ I J : Type} {n : Nat}

def finiteAverage (s : List Θ) (w : Θ → K) : Average Θ K where
  eval f := total s (fun t => w t * f t)
  zero := by simp only [Semiring.mul_zero,total_zero]
  add f g := by simp only [Semiring.left_distrib,total_add]
  scale a f := by
    rw [← total_left]
    apply congrArg (total _)
    funext j
    grind

theorem avg_sub (E : Average Θ K) (f g : Θ → K) :
    E.eval (fun t => f t - g t) = E.eval f - E.eval g := by
  have t := E.add (fun t => f t - g t) g
  have z : (fun t => f t - g t + g t) = f := by funext t; grind
  rw [z] at t
  grind

theorem avg_const (E : Average Θ K) (h : E.eval (fun _ => 1) = 1) (k : K) :
    E.eval (fun _ => k) = k := by
  have t := E.scale k (fun _ => 1)
  simp only [h,Semiring.mul_one] at t
  exact t

theorem avg_trace (E : Average Θ K) (G : Frame I) (M : Θ → Mat I K) :
    E.eval (fun t => tr G (M t)) = tr G (E.mat M) :=
  E.total_comm G.items (fun t i => M t i i)

variable [Hermitian K]

theorem finite_positive (s : List Θ) (w : Θ → K) (hw : ∀ t ∈ s, Squares (w t)) (f : Θ → K) :
    Squares ((finiteAverage s w).eval (fun t => sq (f t))) :=
  Squares.sum_mem s _ (fun t ht => (hw t ht).mul (.norm (f t)))

theorem avg_variance (E : Average Θ K) (h : E.eval (fun _ => 1) = 1) (f : Θ → K)
    (hb : E.eval (fun t => bar (f t)) = bar (E.eval f)) :
    E.eval (fun t => sq (f t - E.eval f)) =
      E.eval (fun t => sq (f t)) - sq (E.eval f) := by
  have q : (fun t => sq (f t - E.eval f)) =
      (fun t => sq (f t) - f t * bar (E.eval f) -
         E.eval f * bar (f t) + sq (E.eval f)) := by
    funext t
    simp only [sq,bar_sub]
    grind
  rw [q,E.add,avg_sub,avg_sub,E.scale_right,E.scale,hb,avg_const E h]
  unfold sq
  grind

theorem avg_hs (E : Average Θ K) (G : Frame I) (M : Θ → Mat I K)
    (h : E.eval (fun _ => 1) = 1) (hs : ∀ t, adj (M t) = M t)
    (hb : adj (E.mat M) = E.mat M)
    (pos : ∀ i j, Squares (E.eval (fun t => sq (M t i j - E.mat M i j)))) :
    Squares (E.eval (fun t => hsSquare G (M t)) - hsSquare G (E.mat M)) := by
  have hc (i j : I) : E.eval (fun t => bar (M t i j)) = bar (E.mat M i j) := by
    have e : (fun t => bar (M t i j)) = fun t => M t j i := by
      funext t
      exact congrFun (congrFun (hs t) j) i
    rw [e]
    exact (congrFun (congrFun hb j) i).symm
  simp only [hs_entrywise,E.total_comm,← total_sub]
  apply Squares.sum
  intro i
  apply Squares.sum
  intro j
  have e := avg_variance E h (fun t => M t i j) (hc i j)
  exact e ▸ pos i j

def observable (R : Θ → Matrix n K) (f g : Pair n → K) (t : Θ) :=
  total (frame n).items (fun i => bar (f i) * total (frame n).items
    (fun j => exchange (R t) i j * g j))

/-- The nonnegativity tests are restricted to actual matrix observables
and their centered squared moduli. -/
structure MomentPos (E : Average Θ K) (R : Θ → Matrix n K) : Prop where
  unital : E.eval (fun _ => 1) = 1
  first : ∀ X : Matrix n K, Squares (E.eval (fun t => sq (tr (Frame.fin n)
    (mul (Frame.fin n) X (R t)))))
  second : ∀ f g : Pair n → K, Squares (E.eval (fun t =>
    sq (observable R f g t - E.eval (observable R f g))))

theorem finite_moments (s : List Θ) (w : Θ → K) (hw : ∀ t ∈ s, Squares (w t))
    (h : total s w = 1) (R : Θ → Matrix n K) : MomentPos (finiteAverage s w) R := by
  refine ⟨?_,fun X => finite_positive s w hw _,fun f g => finite_positive s w hw _⟩
  change total s (fun t => w t * 1) = 1
  simpa only [Semiring.mul_one] using h

def sample (R : Θ → Matrix n K) (B : Pair n → J → K) (t : Θ) :=
  sandwichForm (frame n) (exchange (R t)) B

theorem avg_sample (E : Average Θ K) (R : Θ → Matrix n K) (B : Pair n → J → K) :
    E.mat (sample R B) =
      sandwichForm (frame n) (E.mat (fun t => exchange (R t))) B := by
  unfold sample sandwichForm
  rw [E.mul_left,E.mul_right]

theorem avg_weighted (E : Average Θ K) (V W : Matrix n K)
    (R : Θ → Matrix n K) (r : Θ → Fin n → K)
    (hR : ∀ t, R t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (B : Pair n → J → K) :
    E.mat (sample R B) =
      sandwichForm (frame n) (weighted (PPT.Bridge.Exchange.coefficient E r))
        (mul (frame n) (adj (tensor (adj W) V)) B) := by
  have hd : E.mat (fun t => exchange (diagonal (r t))) = weighted (PPT.Bridge.Exchange.coefficient E r) := by
    funext p q
    obtain ⟨i,j⟩ := p
    obtain ⟨k,l⟩ := q
    rw [averaged_exchange_entry]
    simp [weighted,Prod.mk.injEq,Prod.swap]
  rw [avg_sample,averaged_congruence (Frame.fin n) E V W R _ hR,hd]
  simp only [sandwichForm,frame,adj_mul,adj_adj,mul_assoc_rect]

/-- A common diagonal presentation, with opposite-side coefficients
zero, determines the dimension factor for the mean. -/
theorem mean_pressure (G : Frame J) (E : Average Θ K) (V W : Matrix n K)
    (R : Θ → Matrix n K) (r : Θ → Fin n → K) (e : Fin n → Bool)
    (hn : 0 < n) (hE : MomentPos E R)
    (hR : ∀ t, R t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (hc : ∀ i j, PPT.Bridge.Exchange.coefficient E r j i = bar (PPT.Bridge.Exchange.coefficient E r i j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0)
    (B : Pair n → J → K) (ht : Squares (tr G (E.mat (sample R B)))) :
    Squares (((n+(samePairs e).length:Nat):K) *
      E.eval (fun t => hsSquare G (sample R B t)) -
      tr G (E.mat (sample R B)) * tr G (E.mat (sample R B))) := by
  let C := mul (frame n) (adj (tensor (adj W) V)) B
  have h := avg_weighted E V W R r hR B
  have hm : adj (E.mat (sample R B)) = E.mat (sample R B) := by
    rw [h]
    exact sandwich_self _ _ _ (weighted_hermitian _ hc)
  have he := avg_hs E G (sample R B) hE.unital
    (fun t => sandwich_self _ _ _ (exchange_hermitian (R t))) hm
    (fun i j => hE.second (fun k => B k i) (fun k => B k j))
  have hs : Squares (((n+(samePairs e).length:Nat):K) * hsSquare G (E.mat (sample R B)) -
      tr G (E.mat (sample R B)) * tr G (E.mat (sample R B))) := by
    rw [h] at ht ⊢
    exact weighted_pressure G e _ hn hc hz C ht
  have a := hs.add ((Squares.natural (n+(samePairs e).length)).mul he)
  have z (x y b t : K) : x*y-t*t+x*(b-y) = x*b-t*t := by grind
  rw [z] at a
  exact a

def traceScore (s : List I) (X : I → Matrix n K) (R : Matrix n K) :=
  total s (fun i => sq (tr (Frame.fin n) (mul (Frame.fin n) (X i) R)))

def energyScore (s : List I) (X : I → Matrix n K) (R : Matrix n K) :=
  total s (fun i => total s (fun j =>
    sq (tr (Frame.fin n) (mul (Frame.fin n)
      (mul (Frame.fin n) (X i) R) (mul (Frame.fin n) (X j) R)))))

theorem sample_moments (s : List I) (X : I → Matrix n K) (G : Frame J)
    (B : Pair n → J → K) (hB : mul G B (adj B) = transposed s X)
    (R : Θ → Matrix n K) (t : Θ) :
    tr G (sample R B t) = traceScore s X (R t) ∧
    hsSquare G (sample R B t) = energyScore s X (R t) := by
  unfold sample sandwichForm
  constructor
  · rw [tr_cycle_rect,mul_assoc_rect,tr_cycle,hB]
    exact first_resolvent_trace (Frame.fin n) s X (R t)
  · rw [sandwich _ _ _ _ (exchange_hermitian (R t)),hB]
    exact square_exchange (Frame.fin n) s X (R t)

/-- Under a common diagonal presentation of R with vanishing exchanges
across the two sides, the first two averaged moments obey the pressure
bound. No spectral count or Frobenius estimate is supplied as input. -/
theorem ppt_averaged_pressure (E : Average Θ K) (V W : Matrix n K)
    (R : Θ → Matrix n K) (r : Θ → Fin n → K) (e : Fin n → Bool)
    (hn : 0 < n) (hE : MomentPos E R)
    (hR : ∀ t, R t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (hc : ∀ i j, PPT.Bridge.Exchange.coefficient E r j i =
      bar (PPT.Bridge.Exchange.coefficient E r i j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0)
    (s : List I) (X : I → Matrix n K) (ppt : IsPPT (density s X)) :
    Squares (((n+(samePairs e).length:Nat):K) *
      E.eval (fun t => energyScore s X (R t)) -
      E.eval (fun t => traceScore s X (R t)) * E.eval (fun t => traceScore s X (R t))) := by
  obtain ⟨J,G,B,hB⟩ := ppt_factor _ _ ppt
  have ht : tr G (E.mat (sample R B)) = E.eval (fun t => traceScore s X (R t)) := by
    rw [← avg_trace]
    apply congrArg E.eval
    funext t
    exact (sample_moments s X G B hB R t).1
  have hs : Squares (tr G (E.mat (sample R B))) := by
    rw [ht]
    unfold traceScore
    rw [E.total_comm]
    exact .sum _ _ (fun i => hE.first (X i))
  have g := mean_pressure G E V W R r e hn hE hR hc hz B hs
  have u : (fun t => hsSquare G (sample R B t)) = fun t => energyScore s X (R t) := by
    funext t
    exact (sample_moments s X G B hB R t).2
  rw [ht,u] at g
  exact g

open Std

/-- The coefficient hypotheses can instead be supplied by real and
imaginary parts satisfying the coefficient equations, including the
opposite-side resonant case. -/
theorem ppt_averaged_of_parts
    {L : Type} [CommRing L] [LE L] [LT L] [LawfulOrderLT L] [IsLinearOrder L] [OrderedRing L]
    (E : Average Θ K) (V W : Matrix n K)
    (R : Θ → Matrix n K) (r : Θ → Fin n → K) (e : Fin n → Bool)
    (hn : 0 < n) (hE : MomentPos E R)
    (hR : ∀ t, R t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (P : Parts K L) (x y : Fin n → L)
    (hf : CoefficientData e x y
       (fun i j => P.re (PPT.Bridge.Exchange.coefficient E r i j))
       (fun i j => P.im (PPT.Bridge.Exchange.coefficient E r i j)))
    (s : List I) (X : I → Matrix n K) (ppt : IsPPT (density s X)) :
    Squares (((n+(samePairs e).length:Nat):K) *
      E.eval (fun t => energyScore s X (R t)) -
      E.eval (fun t => traceScore s X (R t)) * E.eval (fun t => traceScore s X (R t))) := by
  obtain ⟨hc,hz⟩ := coefficients_of_parts P e x y _ hf
  exact ppt_averaged_pressure E V W R r e hn hE hR hc hz s X ppt

end PPT.Inertia


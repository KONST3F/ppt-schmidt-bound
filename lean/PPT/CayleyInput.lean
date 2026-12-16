import PPT.BalancedInput

/-!
# Recover the coefficient data from a Cayley convergence hypothesis

The geometric-power argument is stated for arbitrary strict disk
points. The scalar disk condition follows from the actual sign split.
Convergence of the trigonometric truncations of the average remains
an analytic hypothesis.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
open PPT.Bridge.Harmonics
open PPT.Finite.Roots (root)
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] 
variable {I Θ : Type} {n m v : Nat}

theorem signed_positive (L : Coordinates K R) (e : Bool) (x : K)
    (h : if e then 0 < L.re x else L.re x < 0) : 0 < L.re (signK e*x) := by
  cases e
  · have hh : signK false*x = 0-x := by simp [signK]; grind
    rw [hh,L.toReadout.sub,L.zero]
    simp at h
    grind
  · simpa only [signK,ite_true,Semiring.one_mul] using (show 0 < L.re x by simpa using h)

theorem signed_den (L : Coordinates K R) (x : K) (hp : 0 < L.re x) :
    1+x ≠ 0 := by
  intro he
  have hh := congrArg L.re he
  rw [L.add,L.one,L.zero] at hh
  grind

theorem signed_cayley (L : Coordinates K R) (x : K) (hp : 0 < L.re x) :
    L.re (sq (cayley x)) < 1 := by
  have h := cayley_den x (signed_den L x hp)
  have he := congrArg (fun t => L.re (sq t)) h
  change L.re (sq ((1+x)*cayley x)) = L.re (sq (1-x)) at he
  rw [L.toReadout.sq_product] at he
  have hu : sq (1+x) = 1+x+bar x+sq x := by
    rw [sq,sq,Hermitian.bar_add,Hermitian.bar_one]
    grind
  have hv : sq (1-x) = 1-x-bar x+sq x := by
    rw [sq,sq,bar_sub,Hermitian.bar_one]
    grind
  rw [hu,hv,L.add,L.add,L.add,L.add,L.toReadout.sub,L.toReadout.sub,L.one,L.real_bar] at he
  have hx : 0 ≤ L.re (sq x) := L.pos _ (Hermitian.cone_norm x)
  apply Classical.byContradiction
  intro hn
  have := mul_le_mul_of_nonneg_left (show 1 ≤ L.re (sq (cayley x)) by grind)
    (show 0 ≤ 1+L.re x+L.re x+L.re (sq x) by grind)
  grind

theorem signed_cayley_product (L : Coordinates K R) (x y : K)
    (hx : 0 < L.re x) (hy : 0 < L.re y) :
    L.re (sq (bar (cayley x)*cayley y)) < 1 := by
  have ha := signed_cayley L x hx
  have hb := signed_cayley L y hy
  have h0 : 0 ≤ L.re (sq (cayley y)) := L.pos _ (Hermitian.cone_norm _)
  have he : sq (bar (cayley x)) = sq (cayley x) := by
    rw [sq,sq,Hermitian.bar_bar]
    grind
  rw [L.toReadout.sq_product,he]
  have := mul_le_mul_of_nonneg_right (show L.re (sq (cayley x)) ≤ 1 by grind) h0
  grind

/-- Only geometric convergence inside the unit disk and convergence of
the finite-product means have to be checked analytically. No particular
value of the exchange coefficient is part of these hypotheses. -/
theorem coefficients_of_means (L : Coordinates K R) (E : Average Θ K)
    (C : Characters E) (F : Limits K) (e : Fin n → Bool) (z : Fin n → K)
    (r : Θ → Fin n → K)
    (hside : ∀ i, if e i then 0 < L.re (z i) else L.re (z i) < 0)
    (hg : ∀ p : K, L.re (sq p) < 1 → F.tends (fun N => p^N) 0)
    (hm : ∀ i j, F.tends (fun N => E.eval (fun θ =>
      bar (truncate C (e i) (cayley (signK (e i)*z i)) N θ) *
      truncate C (e j) (cayley (signK (e j)*z j)) N θ))
      (PPT.Bridge.Exchange.coefficient E r i j)) :
    (∀ i j, (bar (z i)+z j)*PPT.Bridge.Exchange.coefficient E r i j =
      signK (e i)+signK (e j)) ∧
    (∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0) := by
  have hp := fun i => signed_positive L (e i) (z i) (hside i)
  have h2 : (2:K) ≠ 0 := by
    intro he
    have := congrArg L.re he
    rw [L.toReadout.two,L.zero] at this
    grind
  exact resolved_exchange_coefficients C F e z _ (fun i => signed_den L _ (hp i)) h2 hm
    (fun i j _ => hg _ (signed_cayley_product L _ _ (hp i) (hp j)))

variable [PPT.Finite.Roots R]

/-- Constructor for the common matrix argument, prior to evaluation
of the angular coefficients. Positivity on the test family and the
two convergence hypotheses remain separate. -/
def from_means (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0)))
    (V W : Matrix n K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W))
    (E : Average Θ K) (A : Θ → Matrix n K) (r : Θ → Fin n → K) (hE : MomentPos E A)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (C : Characters E) (F : Limits K)
    (hg : ∀ p : K, L.re (sq p) < 1 → F.tends (fun N => p^N) 0)
    (hm : let e := fun i => positiveSide (L.re (z i))
      ∀ i j, F.tends (fun N => E.eval (fun θ =>
        bar (truncate C (e i) (cayley (signK (e i)*z i)) N θ) *
        truncate C (e j) (cayley (signK (e j)*z j)) N θ))
        (PPT.Bridge.Exchange.coefficient E r i j)) : BalancedInput K R Θ n m :=
  let e := fun i => positiveSide (L.re (z i))
  have hsides := (split_of_diagonalization L alg a Y ppt disk hd hw hs hphase hreal
    V W z h hdiag).1
  have hc := coefficients_of_means L E C F e z r hsides hg hm
  ⟨L,alg,a,Y,ppt,disk,hw,hs,hphase,hreal,V,W,E,A,r,hE,hA,z,h,hdiag,hc.1,hc.2⟩

end
end PPT.Inertia


import PPT.Finite.PhaseCenter

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Both mixed disk bounds from a matrix pencil

The remaining analytic requirements are explicit: the signed energy,
the odd-dimensional defect relation and the individual disk estimates.
The chart hypotheses do not contain the aggregate budgets or (19).
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Geometry Roots
variable {K : Type} [Field K] [Hermitian K] {n m v : Nat}
variable {I : Type} {J : Type w} [Roots R]

/-- Pointwise assumptions before summation over letters. The energy
is allowed to have either sign. In the second chart, the energy input
comes from the same quadratic form applied to the new direction. -/
structure ChartData (n v : Nat) (β δ z M H : R) (A : List I) (w : I → R)
    (t c : I → C R) (F : List J) (p : J → R) (b : J → Bool)
    (f g : J → I → C R) where
  mixed : β*H ≤ PPT.Analytic.total A (fun i => w i*energy F p b f g i)
  odd : n%2=1 → ∀ i ∈ A, ∀ u r : R,
      1+sqNorm u r-(z+Geometry.direction u r (t i).re (t i).im)^2 ≤
        δ+2*(n:R)*sqNorm u r-2*Geometry.direction u r (c i).re (c i).im
  first : let D := (n:R)
    ∀ a ρ : R, 0 < a → a ≤ 7/10 → 0 < ρ → 2*D*ρ+δ ≤ 1-a*a →
      ∀ i ∈ A, energy F p b f g i*(D*ρ)^2 ≤
        diskFactor D δ a ρ (root (majorK D δ)/(2*D)) (some (1-a*a)) *
          (ρ+sqNorm ((c i).re/(2*D)) (-((c i).im/(2*D))))
  second : let D := (n:R)
    let T := tailT D β (M*M-magnitude z*magnitude z)
    n=6 → v=0 →
    ∀ a k Q ρ : R, 0 < a → a ≤ 7/10 → 0 < k → 0 < Q → 0 < ρ →
      threshold D k T ≤ Q → ρ*Q ≤ margin a k δ (magnitude z) →
      ∀ r, unitVector A r → norm (observation A r t) ≤ T^2 →
        let cr := observation A r c
        let tr := observation A r t
        energyAt A F p b f g r*(D*ρ)^2 ≤
          diskFactor D δ a ρ ((root (majorK D δ)+(1+k)*magnitude z*T)/Q) none *
            (ρ+sqNorm ((cr.re-(1+k)*z*tr.re)/Q) ((cr.im-(1+k)*z*tr.im)/Q))

theorem odd_trace (s : Controls R n v) (hd : n%2 = 1) (hp : v%2 = n%2) :
    1-s.δ ≤ s.x^2 := by
  have hv := natCast_le_natCast_of_le (R := R) 1 v (by omega)
  have := s.signs.1
  have h1 := le_sq (nn (1-s.δ)) (show root (1-s.δ) ≤ s.x by grind)
  have := s.delta.2
  have := pos_natCast_of_pos (R := R) n (by omega)
  have := pos_div (show (0:R) < 1 by grind) (show 0 < 3*(n:R) by grind)
  rw [sq _ (by grind)] at h1
  exact h1

theorem beta_lt_one (s : Controls R n v) (hd : 6 ≤ n) : s.β < 1 := by
  have := PPT.Finite.six (R := R) hd
  have hb : (1:R)/((n:R)-1) ≤ 1/5 := by rw [div_le (by grind)]; grind
  have := s.beta.2
  grind


theorem combined_charts (s : Controls R n v) (hd : 6 ≤ n) (hp : v%2=n%2)
    {A : List I} {w : I → R} {t c : I → C R} {F : List J} {p : J → R}
    {b : J → Bool} {f g : J → I → C R} {z H : R} (hx : s.x=magnitude z)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hs : PPT.Analytic.total A w=s.β)
    (ht : PPT.Analytic.total A (fun i => w i*norm (t i)) ≤ (1-s.β)*(s.m*s.m-s.x*s.x))
    (htr : ∀ a, unitVector A a → norm (observation A a t) ≤ (n:R)^2)
    (hc : ∀ a, unitVector A a → norm (observation A a c) ≤ majorK (n:R) s.δ)
    (hi : ∀ i ∈ A, norm (c i) ≤ majorK (n:R) s.δ)
    (h : ChartData n v s.β s.δ z s.m H A w t c F p b f g) :
    FirstLetters n s.β s.δ s.x s.m H ∧ SecondLetters n v s.β s.δ s.x s.m H := by
  have hz : z^2=s.x^2 := by rw [hx,(magnitude_laws _).2.2.2.1]
  constructor
  · refine ⟨I,A,w,fun i => (c i).re,fun i => (c i).im,
        fun i => (t i).re,fun i => (t i).im,energy F p b f g,z,hz,hw,hs,h.mixed,hi,?_,h.first⟩
    intro ho
    refine ⟨?_,h.odd ho⟩
    have hh := odd_trace s ho hp
    have := beta_lt_one s hd
    exact le_trans ht (mul_le_mul_of_nonneg_left (by grind) (by grind))
  · refine second_letters F p b f g hz hw (by grind) h.mixed ht htr hc ?_
    rw [hx]
    exact h.second

/-- Matrix-to-chart transfer. The disk test supplies both pointwise
caps for unit combinations. The PPT condition supplies the full trace
budget needed for the odd and balanced charts. -/
theorem matrix_letters (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n) (hp : v%2=n%2)
    (hphase : L.im (traceSq (Y 0))=0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (PPT.Inertia.weight L.toReadout a) = 1)
    (s : Controls R n v) (hb : s.β=1-PPT.Inertia.weight L.toReadout a 0)
    (hδ : s.δ=defect L (Y 0)) (hx : s.x=realTrace L (Y 0))
    (hm : s.m=traceBudget (n:R) s.β s.δ)
    {F : List J} {p : J → R} {b : J → Bool} {f g : J → Fin (m+1) → C R} {H : R}
    (h : ChartData n v s.β s.δ (L.re (tr (Frame.fin n) (Y 0))) s.m H
      ((List.finRange m).map Fin.succ) (PPT.Inertia.weight L.toReadout a)
      (traceValue L Y) (centerValue L Y) F p b f g) :
    FirstLetters n s.β s.δ s.x s.m H ∧ SecondLetters n v s.β s.δ s.x s.m H := by
  rw [List.finRange_succ,PPT.Analytic.total_cons] at hs
  have hβ : PPT.Analytic.total ((List.finRange m).map Fin.succ)
      (PPT.Inertia.weight L.toReadout a)=s.β := by grind
  have ht := tail_budget L alg a Y ppt disk hd hphase (beta_lt_one s hd) (by grind) hβ
  rw [← hδ,← hm,← hx] at ht
  have hc := unit_center_cap L alg Y disk hd
  have hi := each_center_cap L alg Y disk hd
  rw [← hδ] at hc hi
  exact combined_charts s hd hp hx (fun i _ => L.pos _ (Hermitian.cone_norm _)) hβ ht
    (unit_trace_cap L alg Y disk) hc hi h

end Phase

end
end PPT.Finite

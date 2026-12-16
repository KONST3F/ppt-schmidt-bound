import PPT.Finite.PhaseDefect

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Spectral separation across a shifted disk

The second chart is invariant under negating the signed trace,
the tail trace and the chosen real part together. This handles
negative real parts without changing the direction of displacement.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Geometry Roots
variable {K : Type} [Field K] [Hermitian K] {n m : Nat}
variable {u v c e Q ρ Λ D δ x y a z k T t t' X : R} [Roots R]

theorem signed_second_chart
    (ha : 0 < a) (ha1 : a ≤ 7/10) (hk : 0 < k) (hQ : 0 < Q) (hr : 0 < ρ)
    (hm : ρ*Q ≤ margin a k δ x) (ht : threshold D k T ≤ Q)
    (hx : 0 ≤ x) (hz : z^2 = x^2) (hT : 0 ≤ T) (ht' : sqNorm t t' ≤ T^2)
    (hK : sqNorm c e ≤ majorK D δ)
    (hc : onChart u v (c-(1+k)*z*t) (e-(1+k)*z*t') Q ρ)
    (hΛ : Λ ≤ δ+2*D*sqNorm u v-2*Geometry.direction u v c e)
    (hl : 2*(1+sqNorm u v)-X^2-(z+Geometry.direction u v t t'-X)^2 ≤ Λ)
    (hy : 0 ≤ y) (hu : X^2+y ≤ 1+sqNorm u v) :
    Sector a (outerRadius ρ ((root (majorK D δ)+(1+k)*x*T)/Q))
      (magnitude X) y (sqNorm u v) := by
  unfold magnitude
  split
  next h =>
    have hh : onChart u v (c-(1+k)*(-z)*(-t)) (e-(1+k)*(-z)*(-t')) Q ρ := by
      rw [show (1+k)*(-z)*(-t)=(1+k)*z*t by grind,
          show (1+k)*(-z)*(-t')=(1+k)*z*t' by grind]
      exact hc
    exact second_chart ha ha1 hk hQ hr hm ht hx (show (-z)^2=x^2 by grind) hT
      (show sqNorm (-t) (-t') ≤ T^2 by unfold sqNorm at *; grind)
      hK hh hΛ (by unfold Geometry.direction at *; grind) (by grind) hy (by grind)
  next =>
    exact second_chart ha ha1 hk hQ hr hm ht hx hz hT ht' hK hc hΛ hl (by grind) hy (by grind)

variable {L : Coordinates K R} {Y : Fin (m+1) → Matrix n K} {B : Matrix n K}

theorem Tail.first_sector (h : Tail L Y B) (disk : DiskTest Y) (alg : EigenvalueExists K)
    (hd : 6 ≤ n) (ha : 0 < a) (ha1 : a ≤ 7/10) (hr : 0 < ρ)
    (hmargin : 2*(n:R)*ρ+PPT.Inertia.defect L (Y 0) ≤ 1-a*a)
    (hK : norm (read L (center (Y 0) B)) ≤ majorK (n:R) (PPT.Inertia.defect L (Y 0)))
    (r z₀ : K) (hrd : onChart (L.re r) (L.im r)
        (L.re (center (Y 0) B)) (L.im (center (Y 0) B)) (2*(n:R)) ρ)
    (hz₀ : HasEigenvalue (shifted (Y 0) B r) z₀) :
    let δ := PPT.Inertia.defect L (Y 0)
    let w := sqNorm (L.re r) (L.im r)
    let U := outerRadius ρ (root (majorK (n:R) δ)/(2*(n:R)))
    Sector a U (magnitude (L.re z₀)) ((L.im z₀)^2) w ∧
      Geometry.defect (magnitude (L.re z₀)) ((L.im z₀)^2) w ≤ 1-a*a := by
  have hD := PPT.Finite.six (R := R) hd
  have hΛ := h.loss_upper disk alg r
  have hl := single_defect L alg (A := shifted (Y 0) B r) (τ := 1+L.re (sq r))
      (h.disk disk r) hz₀
  have hu := h.disk disk r _ hz₀
  rw [L.norm] at hΛ hl
  rw [L.norm,L.norm] at hu
  obtain ⟨h0,_,_,hm,_⟩ := magnitude_laws (L.re z₀)
  dsimp only
  apply first_chart (show 0 < (n:R) by grind) ha ha1 hr hmargin
      (c := L.re (center (Y 0) B)) (e := L.im (center (Y 0) B))
      (u := L.re r) (v := L.im r) hK hrd hΛ
  · unfold Geometry.defect sqNorm
    grind
  · exact h0
  · exact sq_nonneg
  · unfold sqNorm; grind


theorem Tail.second_sector (h : Tail L Y B) (disk : DiskTest Y) (alg : EigenvalueExists K)
    (hn : n%2=0) (ha : 0 < a) (ha1 : a ≤ 7/10)
    (hk : 0 < k) (hQ : 0 < Q) (hr : 0 < ρ)
    (hm : ρ*Q ≤ margin a k (PPT.Inertia.defect L (Y 0)) (realTrace L (Y 0)))
    (ht : threshold (n:R) k T ≤ Q)
    (hT : 0 ≤ T) (ht' : norm (read L (tr (Frame.fin n) B)) ≤ T^2)
    (hK : norm (read L (center (Y 0) B)) ≤ majorK (n:R) (PPT.Inertia.defect L (Y 0)))
    (r z₀ : K) (hrd : onChart (L.re r) (L.im r)
        (L.re (center (Y 0) B)-(1+k)*L.re (tr (Frame.fin n) (Y 0))*L.re (tr (Frame.fin n) B))
        (L.im (center (Y 0) B)-(1+k)*L.re (tr (Frame.fin n) (Y 0))*L.im (tr (Frame.fin n) B))
        Q ρ)
    (hz₀ : HasEigenvalue (shifted (Y 0) B r) z₀) :
    let δ := PPT.Inertia.defect L (Y 0)
    let w := sqNorm (L.re r) (L.im r)
    let U := outerRadius ρ ((root (majorK (n:R) δ)+(1+k)*realTrace L (Y 0)*T)/Q)
    Sector a U (magnitude (L.re z₀)) ((L.im z₀)^2) w := by
  have hp : 0 ≤ L.re (sq r) := L.pos _ (Hermitian.cone_norm _)
  have hΛ := h.loss_upper disk alg r
  have hl := even_loss L alg (A := shifted (Y 0) B r) (τ := 1+L.re (sq r))
      (h.disk disk r) (by grind) hn hz₀
  have hu := h.disk disk r _ hz₀
  rw [shifted_real] at hl
  rw [L.norm] at hΛ hl
  rw [L.norm,L.norm] at hu
  obtain ⟨hx,_,_,hz,_⟩ := magnitude_laws (L.re (tr (Frame.fin n) (Y 0)))
  dsimp only
  exact signed_second_chart ha ha1 hk hQ hr hm ht hx hz.symm hT
    (t := L.re (tr (Frame.fin n) B)) (t' := L.im (tr (Frame.fin n) B)) ht'
    (c := L.re (center (Y 0) B)) (e := L.im (center (Y 0) B)) hK
    (u := L.re r) (v := L.im r) (X := L.re z₀) hrd hΛ hl sq_nonneg hu

end Phase

end
end PPT.Finite

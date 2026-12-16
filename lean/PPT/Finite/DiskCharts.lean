import PPT.Finite.DiskGeometry
import PPT.Finite.SecondDisk

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Geometry of the two displacement choices in (17) and (20)

Use real coordinates (u,v) for ζ and (c,e) for the displacement
numerator. Thus the center is (c/Q,-e/Q). An admissible ρ is allowed
to be smaller than the maximal value: no monotonicity in ρ is used.
-/

namespace Geometry

def sqNorm (u v : R) := u^2+v^2
def direction (u v c e : R) := u*c-v*e
def onChart (u v c e Q ρ : R) : Prop :=
  sqNorm (u-c/Q) (v+e/Q) ≤ ρ+sqNorm (c/Q) (e/Q)

variable {u v c e Q ρ D δ a x y Λ off : R}

theorem sqNorm_nn (u v : R) : 0 ≤ sqNorm u v := by
  have := sq_nonneg (a := u); have := sq_nonneg (a := v)
  unfold sqNorm; grind

theorem onChart_iff (hp : 0 < Q) :
    onChart u v c e Q ρ ↔ Q*sqNorm u v - 2*direction u v c e ≤ Q*ρ := by
  have he := congrArg (fun z => z*v) (Field.div_mul_cancel (x := e) (show Q ≠ 0 by grind))
  have hc := congrArg (fun z => z*u) (Field.div_mul_cancel (x := c) (show Q ≠ 0 by grind))
  unfold onChart sqNorm direction
  rw [← mul_le_mul_iff_of_pos_left hp]
  grind

/-- A common center cap gives a common outer-radius cap. -/
theorem cauchy {u v c e : R} :
    (direction u v c e)^2 ≤ sqNorm u v*sqNorm c e := by
  have := sq_nonneg (a := u*e+v*c)
  unfold sqNorm direction
  grind

theorem abs_projection {u v c e x y : R}
    (huv : sqNorm u v ≤ x^2) (hce : sqNorm c e ≤ y^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : direction u v c e ≤ x*y := by
  apply PPT.Finite.of_sq (mul_nonneg hx hy)
  refine le_trans cauchy ?_
  have h := (Bound.mul ⟨sqNorm_nn u v,huv⟩ ⟨sqNorm_nn c e,hce⟩).le
  grind

theorem linear_norm {s t l : R} (h : sqNorm c e ≤ s^2) (h' : sqNorm u v ≤ t^2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hl : 0 ≤ l) :
    sqNorm (c+l*u) (e+l*v) ≤ (s+l*t)^2 := by
  have hp := abs_projection (u := c) (v := e) (c := u) (e := -v) h
    (by unfold sqNorm at *; grind : sqNorm u (-v) ≤ t^2) hs ht
  have := mul_le_mul_of_nonneg_left hp hl
  have := mul_le_mul_of_nonneg_left h' (sq_nonneg (a := l))
  unfold sqNorm direction at *
  grind

variable [Roots R]
open Roots

theorem chart_radius (hc : onChart u v c e Q ρ) (hr : 0 < ρ) (ho : 0 ≤ off)
    (hb : sqNorm (c/Q) (e/Q) ≤ off^2) :
    Bound (sqNorm u v) (outerRadius ρ off) := by
  let t := root (ρ+off*off)
  have he : t^2 = ρ+off*off := sq _ (by have := mul_nonneg ho ho; grind)
  have hm : sqNorm (u-c/Q) (v+e/Q) ≤ t^2 := by unfold onChart at hc; grind
  have hn : sqNorm (c/Q) (-(e/Q)) ≤ off^2 := by unfold sqNorm at *; grind
  have h := linear_norm hm hn (show 0 ≤ t from nn _) ho (show (0:R) ≤ 1 by grind)
  have h1 : sqNorm u v ≤ (t+off)^2 := by unfold sqNorm at *; grind
  exact ⟨sqNorm_nn _ _,h1⟩

omit [Roots R] in
theorem center_bound {s : R} (hp : 0 < Q) (h : sqNorm c e ≤ s^2) :
    sqNorm (c/Q) (e/Q) ≤ (s/Q)^2 := by
  have hn : Q ≠ 0 := by grind
  have hc := congrArg (fun z => z^2) (Field.div_mul_cancel (x := c) hn)
  have he := congrArg (fun z => z^2) (Field.div_mul_cancel (x := e) hn)
  have hs := congrArg (fun z => z^2) (Field.div_mul_cancel (x := s) hn)
  rw [← mul_le_mul_iff_of_pos_right (sq_pos hn)]
  unfold sqNorm at *
  grind

theorem first_chart (hD : 0 < D) (ha : 0 < a) (ha1 : a ≤ 7/10)
    (hr : 0 < ρ) (hmargin : 2*D*ρ+δ ≤ 1-a*a)
    (hk : sqNorm c e ≤ majorK D δ)
    (hc : onChart u v c e (2*D) ρ)
    (hΛ : Λ ≤ δ+2*D*sqNorm u v-2*direction u v c e)
    (hl : defect x y (sqNorm u v) ≤ Λ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x*x+y ≤ 1+sqNorm u v) :
    Sector a (outerRadius ρ (root (majorK D δ)/(2*D))) x y (sqNorm u v) ∧
    defect x y (sqNorm u v) ≤ 1-a*a := by
  have hp : 0 < 2*D := by grind
  have hh := (onChart_iff hp).mp hc
  have hm : defect x y (sqNorm u v) ≤ 1-a*a := by grind
  have he : sqNorm c e ≤ (root (majorK D δ))^2 := by
    rw [sq _ (le_trans (sqNorm_nn c e) hk)]
    exact hk
  have hb := center_bound hp he
  have hR := chart_radius hc hr (nn_div (nn _) hp) hb
  have hw := hR.nn
  have hx' : a ≤ x := by
    apply PPT.Finite.of_sq hx
    unfold defect at hm
    grind
  exact ⟨⟨ha,ha1,hx',hy,hR,hu⟩,hm⟩


omit [Roots R] in
theorem young {k z X : R} (hk : 0 < k) :
    X^2+(z-X)^2 ≤ (2+1/k)*X^2+(1+k)*z^2 := by
  rw [← mul_le_mul_iff_of_pos_left hk]
  have he := congrArg (fun t => t*X^2) (Field.div_mul_cancel (x := (1:R)) (show k ≠ 0 by grind))
  have hs := sq_nonneg (a := k*z+X)
  grind

omit [Roots R] in
theorem shifted_defect {k z X t T w p : R}
    (hk : 0 < k) (hm : ρ*Q ≤ margin a k δ x)
    (ht : threshold D k T ≤ Q)
    (hw : 0 ≤ w) (hX : x^2 = z^2) (htt : t^2 ≤ w*T^2)
    (hx : 0 ≤ X)
    (hd : Q*w-2*(p-(1+k)*z*t) ≤ Q*ρ)
    (hl : 2*(1+w)-X^2-(z+t-X)^2 ≤ Λ)
    (hu : Λ ≤ δ+2*D*w-2*p) : a ≤ X := by
  have hh := young (z := z+t) (X := X) hk
  have hq := mul_le_mul_of_nonneg_right ht hw
  have ht' := mul_le_mul_of_nonneg_left htt (show 0 ≤ 1+k by grind)
  have he := congrArg (fun b => (1+k)*b) hX
  have hp := pos_div (show (0:R) < 1 by grind) hk
  apply PPT.Finite.of_sq hx
  rw [← mul_le_mul_iff_of_pos_left (show 0 < 2+1/k by grind)]
  unfold margin at hm
  unfold threshold at hq
  grind

omit [Roots R] in
theorem displaced_center {z k T t t' K : R} (hk : 0 < k)
    (hx : 0 ≤ x) (hz : z^2 = x^2) (ht : 0 ≤ T) (hT : sqNorm t t' ≤ T^2)
    (hK : 0 ≤ K) (hc : sqNorm c e ≤ K^2) :
    sqNorm (c-(1+k)*z*t) (e-(1+k)*z*t') ≤ (K+(1+k)*x*T)^2 := by
  have hp : sqNorm (-z*t) (-z*t') ≤ (x*T)^2 := by
    have := mul_le_mul_of_nonneg_left hT (sq_nonneg (a := z))
    have := congrArg (fun a => a*T^2) hz
    unfold sqNorm at *
    grind
  have := linear_norm hc hp hK (mul_nonneg hx ht) (show 0 ≤ 1+k by grind)
  unfold sqNorm at *
  grind

/-- The second chart requires the odd-parity estimate on the remaining
real parts. Its shifted center uses the actual signed trace z, not x. -/
theorem second_chart {z k T t t' X : R}
    (ha : 0 < a) (ha1 : a ≤ 7/10) (hk : 0 < k) (hQ : 0 < Q) (hr : 0 < ρ)
    (hm : ρ*Q ≤ margin a k δ x) (ht : threshold D k T ≤ Q)
    (hx : 0 ≤ x) (hz : z^2 = x^2) (hT : 0 ≤ T) (ht' : sqNorm t t' ≤ T^2)
    (hK : sqNorm c e ≤ majorK D δ)
    (hc : onChart u v (c-(1+k)*z*t) (e-(1+k)*z*t') Q ρ)
    (hΛ : Λ ≤ δ+2*D*sqNorm u v-2*direction u v c e)
    (hl : 2*(1+sqNorm u v)-X^2-(z+direction u v t t'-X)^2 ≤ Λ)
    (hX : 0 ≤ X) (hy : 0 ≤ y) (hu : X*X+y ≤ 1+sqNorm u v) :
    Sector a (outerRadius ρ ((root (majorK D δ)+(1+k)*x*T)/Q)) X y (sqNorm u v) := by
  have h₀ := le_trans (sqNorm_nn _ _) hK
  have he : sqNorm c e ≤ (root (majorK D δ))^2 := by rw [sq _ h₀]; exact hK
  have hb := center_bound hQ (displaced_center hk hx hz hT ht' (nn _) he)
  have hoff : 0 ≤ (root (majorK D δ)+(1+k)*x*T)/Q := by
    apply nn_div _ hQ
    have := nn (majorK D δ)
    have := mul_nonneg (mul_nonneg (show 0 ≤ 1+k by grind) hx) hT
    grind
  have hR := chart_radius hc hr hoff hb
  have ht2 := le_trans (cauchy (u := u) (v := v) (c := t) (e := t'))
    (mul_le_mul_of_nonneg_left ht' hR.nn)
  have hd := (onChart_iff hQ).mp hc
  refine ⟨ha,ha1,shifted_defect hk hm ht hR.nn hz.symm ht2 hX ?_ hl hΛ,hy,hR,hu⟩
  unfold direction at hd ⊢
  grind

end Geometry

end
end PPT.Finite

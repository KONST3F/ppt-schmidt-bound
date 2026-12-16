import PPT.Finite.ModeSupport

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Cauchy support implies the mixed disk estimate

The three zero-mean tests cancel the variable terms of the loss exactly.
A bound for every finite band then passes to the signed angular energy
through its upper-envelope property.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Geometry
open Roots (root)
variable {K : Type} [Field K] [Hermitian K] {n : Nat}
variable [Roots R] {a ρ c e Q off U : R} {limit : Option R}

theorem square_projection {V s M : R} (hρ : 0 < ρ) (hs : 0 ≤ s) (hv : 0 ≤ V)
    (h : ρ*V ≤ root s*(root V*M)) : V*ρ^2 ≤ M^2*s := by
  by_cases hz : root V=0
  · have := Roots.sq _ hv
    have := mul_nonneg (sq_nonneg (a := M)) hs
    grind
  have hp : 0 < root V := by have := Roots.nn V; grind
  have he := Roots.sq _ hv
  have hh : ρ*root V ≤ root s*M := by
    rw [← mul_le_mul_iff_of_pos_left hp]
    have := congrArg (fun y => ρ*y) he
    grind
  have hm := le_sq (mul_nonneg (show 0 ≤ ρ by grind) (Roots.nn _)) hh
  have := congrArg (fun y => ρ^2*y) he
  have := congrArg (fun y => y*M^2) (Roots.sq _ hs)
  grind

theorem slope_square {M : R}
    (ha : 0<a) (ha' : a ≤ 7/10) (hu : 0 ≤ U) (hl : ∀ l, limit = some l → 0 ≤ l) :
    (slope a U limit*M)^2 =
       primitiveFactor (cap a U (coef a) limit)*(M/gap a U)^2 := by
  obtain ⟨h0,h1⟩ := cap_bounds ha ha' hu hl
  have h := Roots.sq _ (factor_nn h0 h1)
  unfold slope
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  have := congrArg (fun y => y*(gap a U)⁻¹^2*M^2) h
  grind

omit [Roots R] in
theorem loss_cancellation (L : Coordinates K R) (D B : Matrix n K)
    (r : K) (κ b W : R) :
    κ*(b*Phase.loss L (shifted D B r) (1+L.re (sq r)) + (n:R)*(W*L.re (sq r)/16))
      + (-κ*(b*(n:R)+(n:R)*W/16))*(L.re (sq r)-ρ)
      + (2*κ*b)*firstTest L D B r + (κ*b)*secondTest L B r =
    κ*(b*(PPT.Inertia.defect L D+(n:R)*ρ)+(n:R)*W*ρ/16) := by
  rw [loss_formula]
  unfold firstTest secondTest
  grind

variable {L : Coordinates K R} {D B : Matrix n K} {d : Bool → Nat → C R}

theorem CauchySupport.finite_band (h : CauchySupport L D B d c e Q ρ)
    (ha : 0 < a) (ha' : a ≤ 7/10) (hr : 0 < ρ) (hl : ∀ l, limit = some l → 0 ≤ l)
    (hs : ∀ r : K, onChart (L.re r) (L.im r) c e Q ρ →
      (∀ l, limit = some l → loss L (shifted D B r) (1+L.re (sq r)) ≤ l) ∧
      ∀ z, HasEigenvalue (shifted D B r) z →
        Sector a U (magnitude (L.re z)) ((L.im z)^2) (sqNorm (L.re r) (L.im r)))
    (hu : U=outerRadius ρ off) (N : Nat) :
    combined N d*ρ^2 ≤ diskFactor (n:R) (PPT.Inertia.defect L D) a ρ off limit *
      (ρ+sqNorm (c/Q) (e/Q)) := by
  let V := combined N d
  let b := coef a
  let κ := root V*slope a U limit
  let M := b*(PPT.Inertia.defect L D+(n:R)*ρ)+(n:R)*U*ρ/16
  have hU : 0 ≤ U := by rw [hu]; exact sq_nonneg
  have h0 : 0 ≤ V := le_trans (band_nonnegative N (d true)) (band_side N d true)
  have hc : 0 ≤ ρ+sqNorm (c/Q) (e/Q) := by
    have := sq_nonneg (a := c/Q)
    have := sq_nonneg (a := e/Q)
    unfold sqNorm
    grind
  obtain ⟨r,z,p,hchart,hcomp,hpair⟩ := h N (-κ*(b*(n:R)+(n:R)*U/16)) (2*κ*b) (κ*b)
  obtain ⟨hlim,hsec⟩ := hs r hchart
  have hb := hcomp.bound hl hlim hsec N d
  have hf : ρ*V ≤ root (ρ+sqNorm (c/Q) (e/Q))*(root V*(slope a U limit*M)) := by
    refine le_trans hpair (mul_le_mul_of_nonneg_left ?_ (Roots.nn _))
    rw [← Semiring.mul_assoc (root V) (slope a U limit) M]
    change _ ≤ κ*M
    have he := loss_cancellation (ρ := ρ) L D B r κ b U
    change _ = κ*M at he
    rw [← he]
    change _ ≤ κ*(b*Phase.loss L (shifted D B r) (1+L.re (sq r)) + (n:R)*(U*L.re (sq r)/16)) at hb
    grind
  have bound := square_projection hr hc h0 hf
  rw [slope_square ha ha' hU hl] at bound
  unfold diskFactor
  rw [← hu]
  exact bound


/-- Analytic inputs: the signed energy is bounded by the supremum of
the positive finite bands, and each separating disk has boundary support.
Neither a disk majorant nor a cutoff constant occurs here. -/
def BandData (L : Coordinates K R) (D B : Matrix n K) (H : R) : Prop :=
  ∃ d : Bool → Nat → C R,
    (∀ M : R, (∀ N : Nat, combined N d ≤ M) → H*(n:R)^2 ≤ M) ∧
    ∀ c e Q ρ : R, 0 < ρ → 0 < Q →
      (∀ r : K, onChart (L.re r) (L.im r) c e Q ρ →
        ∀ z, HasEigenvalue (shifted D B r) z → L.re z ≠ 0) →
      CauchySupport L D B d c e Q ρ

theorem BandData.estimate {H : R} (h : BandData L D B H) : DiskEstimate L D B H := by
  obtain ⟨d,hP,hC⟩ := h
  intro a ρ c e Q off limit ha ha' hr hQ _ _ hl hs
  have hc := hC c e Q ρ hr hQ (by
    intro r hd z hz
    have hu := ((hs r hd).2 z hz).real
    unfold magnitude at hu
    split at hu <;> grind)
  have hρ : 0 < ρ^2 := by rw [Semiring.pow_two]; exact mul_pos hr hr
  rw [show H*((n:R)*ρ)^2 = (H*(n:R)^2)*ρ^2 by grind,← le_div hρ]
  apply hP
  intro N
  rw [le_div hρ]
  exact hc.finite_band ha ha' hr hl hs rfl N

end Phase

end
end PPT.Finite

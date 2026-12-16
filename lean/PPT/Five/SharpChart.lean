
import PPT.Five.SharpUniform
import PPT.Finite.ModeDisk

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section
set_option maxHeartbeats 1500000
variable {n : Nat}

/-- The remaining pointwise scalar input for a sharpened chart. -/
def SharpSectorBound5 (a U L B₀ : ℝ) : Prop :=
  ∀ x y w : ℝ, Geometry.Sector a U x y w → Geometry.defect x y w ≤ L →
    Geometry.qnorm x y*primitiveChord5 (Geometry.qreal x y)*
      Roots.root (PPT.Finite.Five.primitiveFactor (Geometry.qnorm x y)) ≤
      B₀*Geometry.defect x y w+w^2/4

theorem primitiveChord_nn5 {x : ℝ} (h : -1<x) : 0 ≤ primitiveChord5 x := by
  unfold primitiveChord5
  split_ifs with hx
  · have hp : 0<3*(1+x) := by linarith
    have H := (div_le_iff₀ hp).2 (show 2*x≤1*(3*(1+x)) by linarith)
    linarith
  · exact inv_nonneg.mpr (by linarith)

theorem sharp_projection5 {a U L B₀ : ℝ} (hP : SharpSectorBound5 a U L B₀)
    {x y w : ℝ} (hs : Geometry.Sector a U x y w) (hL : Geometry.defect x y w ≤ L)
    (p : Nat → PPT.Finite.Phase.C ℝ)
    (hp : PPT.Finite.Five.ChordSegment
      (Geometry.qnorm x y) (primitiveChord5 (Geometry.qreal x y)) p)
    (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ) (e : Bool) :
    PPT.Finite.Five.aligned N (d e) p ≤ Roots.root (PPT.Finite.Five.combined N d)*
      (B₀*Geometry.defect x y w+U*w/4) := by
  obtain ⟨hphase,hreal,_,_⟩ := Geometry.cayley_bounds hs
  have hU : 0≤U := hs.radius.nn.trans hs.radius.le
  have hden : 0<2+U+2*a := by linarith [hs.pos]
  have hq : Geometry.qnorm x y < 1 := hphase.trans_lt ((div_lt_iff₀ hden).2 (by linarith [hs.pos]))
  have hgap : -1<Geometry.qreal x y := by
    have H : -1 < -U/(2+U+2*a) := (lt_div_iff₀ hden).2 (by linarith [hs.pos])
    exact H.trans_le hreal
  have hq0 : 0 ≤ Geometry.qnorm x y := div_nonneg hs.base.2.1 hs.base.1.le
  have hJ := primitiveChord_nn5 hgap
  have hB := PPT.Finite.Five.chord_band hp hq0 hq N
  have hAll : 0 ≤ PPT.Finite.Five.combined N d :=
    (PPT.Finite.Five.band_nonnegative N (d true)).trans (PPT.Finite.Five.band_side N d true)
  let D := Roots.root (PPT.Finite.Five.combined N d)
  let C := Geometry.qnorm x y*primitiveChord5 (Geometry.qreal x y)*
      Roots.root (PPT.Finite.Five.primitiveFactor (Geometry.qnorm x y))
  have hproj := PPT.Finite.Five.mode_projection N d e p (Roots.nn _) (show 0≤C by
    unfold C
    exact mul_nonneg (mul_nonneg hq0 hJ) (Roots.nn _)) (Roots.sq _ hAll).symm hB
  have hw := mul_le_mul_of_nonneg_right hs.radius.le hs.radius.nn
  have ht := hP x y w hs hL
  have hT : C≤B₀*Geometry.defect x y w+U*w/4 := by unfold C; linarith
  exact hproj.trans (mul_le_mul_of_nonneg_left hT (Roots.nn _))

open Geometry
theorem SharpComponents5.mixed_bound {D B : PPT.Singular.Matrix n ℂ} {r : ℂ}
    {z : Fin n → ℂ} {p : Fin n → Nat → PPT.Finite.Phase.C ℝ} {a U L B₀ : ℝ}
    (h : SharpComponents5 complexCoordinates D B r z p)
    (hP : SharpSectorBound5 a U L B₀)
    (hL : Phase.loss complexCoordinates (shifted D B r)
      (1+complexCoordinates.re (PPT.Trace.sq r)) ≤ L)
    (hs : ∀ z, PPT.Singular.HasEigenvalue (shifted D B r) z →
      Sector a U (magnitude z.re) (z.im^2) (sqNorm r.re r.im))
    (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ) :
    boundaryPair5 complexCoordinates N d z p ≤ Roots.root (PPT.Finite.Five.combined N d)*
      (B₀*Phase.loss complexCoordinates (shifted D B r) (1+complexCoordinates.re (PPT.Trace.sq r)) +
        (n:ℝ)*(U*complexCoordinates.re (PPT.Trace.sq r)/4)) := by
  have hi (i : Fin n) := hs _ (h.1.1 i)
  have hn (i : Fin n) (_ : i ∈ List.finRange n) :
      0 ≤ componentLoss complexCoordinates r (z i) := (hi i).base.2.2
  have hx (i : Fin n) (hmem : i ∈ List.finRange n) :
      componentLoss complexCoordinates r (z i) ≤ L := by
    have hc := PPT.Analytic.each_le_total _ hn hmem
    rw [h.1.loss] at hc
    exact hc.trans hL
  have hq := PPT.Analytic.total_mono (List.finRange n)
    (fun i hmem => sharp_projection5 hP (hi i) (hx i hmem) (p i) (h.2 i) N d
        (positiveSide (z i).re))
  rw [PPT.Analytic.total_scale,PPT.Analytic.total_add,PPT.Analytic.total_scale,
    PPT.Analytic.total_const,List.length_finRange] at hq
  rw [← h.1.loss,complexCoordinates.norm]
  exact hq

/-- The Cauchy correction uses the same three mean-zero tests as the
    ordinary finite-dimensional bound, but with the sharper coefficient. -/
theorem SharpSupport5.finite_band5 {D B : PPT.Singular.Matrix n ℂ}
    {d : Bool → Nat → PPT.Finite.Phase.C ℝ} {a ρ c e Q U L B₀ : ℝ}
    (h : SharpSupport5 complexCoordinates D B d c e Q ρ)
    (hρ : 0<ρ) (hP : SharpSectorBound5 a U L B₀)
    (hs : ∀ r : ℂ, onChart r.re r.im c e Q ρ →
      Phase.loss complexCoordinates (shifted D B r) (1+complexCoordinates.re (PPT.Trace.sq r)) ≤ L ∧
      ∀ z, PPT.Singular.HasEigenvalue (shifted D B r) z →
        Sector a U (magnitude z.re) (z.im^2) (sqNorm r.re r.im))
    (N : Nat) :
    PPT.Finite.Five.combined N d * ρ^2 ≤
      (B₀*(PPT.Inertia.defect complexCoordinates D+(n:ℝ)*ρ)+(n:ℝ)*U*ρ/4)^2 *
        (ρ+sqNorm (c/Q) (e/Q)) := by
  let V := PPT.Finite.Five.combined N d
  let κ := Roots.root V
  let M := B₀*(PPT.Inertia.defect complexCoordinates D+(n:ℝ)*ρ)+(n:ℝ)*U*ρ/4
  have h0 : 0≤V :=
    (PPT.Finite.Five.band_nonnegative N (d true)).trans (PPT.Finite.Five.band_side N d true)
  have hc : 0 ≤ ρ+sqNorm (c/Q) (e/Q) := by
    unfold sqNorm
    positivity
  obtain ⟨r,z,p,hchart,hcomp,hpair⟩ := h N (-κ*(B₀*(n:ℝ)+(n:ℝ)*U/4)) (2*κ*B₀) (κ*B₀)
  obtain ⟨hlim,hsec⟩ := hs r hchart
  have hb := hcomp.mixed_bound hP hlim hsec N d
  have hf : ρ*V ≤ Roots.root (ρ+sqNorm (c/Q) (e/Q))*(Roots.root V*M) := by
    refine hpair.trans (mul_le_mul_of_nonneg_left ?_ (Roots.nn _))
    let S := Phase.loss complexCoordinates (shifted D B r) (1+complexCoordinates.re (PPT.Trace.sq r))
    let W := complexCoordinates.re (PPT.Trace.sq r)
    have hEQ := Phase.loss_cancellation (ρ := ρ) complexCoordinates D B r κ B₀ (4*U)
    change κ*(B₀*S+(n:ℝ)*(4*U*W/16))
      + (-κ*(B₀*(n:ℝ)+(n:ℝ)*(4*U)/16))*(W-ρ)
      + (2*κ*B₀)*firstTest complexCoordinates D B r
      + (κ*B₀)*secondTest complexCoordinates B r =
        κ*(B₀*(PPT.Inertia.defect complexCoordinates D+(n:ℝ)*ρ)+(n:ℝ)*(4*U)*ρ/16) at hEQ
    change boundaryPair5 complexCoordinates N d z p + (-κ*(B₀*(n:ℝ)+(n:ℝ)*U/4))*(W-ρ) +
      (2*κ*B₀)*firstTest complexCoordinates D B r + (κ*B₀)*secondTest complexCoordinates B r ≤ κ*M
    change boundaryPair5 complexCoordinates N d z p≤κ*(B₀*S+(n:ℝ)*(U*W/4)) at hb
    dsimp only [M]
    linarith only [hb,hEQ]
  exact Phase.square_projection hρ hc h0 hf

theorem estimate_of_sharp_uniform5 {D B : PPT.Singular.Matrix n ℂ} {H : ℝ}
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ)
    (hp : ∀ M : ℝ, (∀ N : Nat, PPT.Finite.Five.combined N d ≤ M) → H*(n:ℝ)^2 ≤ M)
    (hS : SharpUniform5 complexCoordinates D B d) {a ρ c e Q off L B₀ : ℝ}
    (hρ : 0<ρ) (hQ : 0<Q) (hP : SharpSectorBound5 a (outerRadius ρ off) L B₀)
    (hs : ∀ r : ℂ, onChart r.re r.im c e Q ρ →
      Phase.loss complexCoordinates (shifted D B r) (1+complexCoordinates.re (PPT.Trace.sq r)) ≤ L ∧
      ∀ z, PPT.Singular.HasEigenvalue (shifted D B r) z →
        Sector a (outerRadius ρ off) (magnitude z.re) (z.im^2) (sqNorm r.re r.im)) :
    H*((n:ℝ)*ρ)^2 ≤
      (B₀*(PPT.Inertia.defect complexCoordinates D+(n:ℝ)*ρ)+(n:ℝ)*outerRadius ρ off*ρ/4)^2 *
        (ρ+sqNorm (c/Q) (e/Q)) := by
  have hc := hS a ρ c e Q off hρ hQ (fun r hr z hz => (hs r hr).2 z hz)
  have hpos : 0<ρ^2 := by positivity
  rw [show H*((n:ℝ)*ρ)^2=(H*(n:ℝ)^2)*ρ^2 by ring,← le_div_iff₀ hpos]
  apply hp
  intro N
  rw [le_div_iff₀ hpos]
  exact hc.finite_band5 hρ hP hs N

#print axioms SharpComponents5.mixed_bound
#print axioms SharpSupport5.finite_band5
#print axioms estimate_of_sharp_uniform5
end
end PPT.Concrete


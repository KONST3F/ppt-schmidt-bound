
import PPT.Five.PrimitiveTableTransfer
import PPT.Five.SharpChart

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Five

noncomputable section
set_option maxHeartbeats 1500000

/-- The arithmetic endpoint bounds and the concrete shift sector meet
    here. This algebraic transfer does not depend on a choice table. -/
theorem sharp_sector_of_envelope5 {a L B₀ U : ℝ} (ha1 : 1≤4*a) (ha2 : 10*a≤7)
    (hL : L=1-a^2) (hB0 : 7≤16*B₀) (hu : U ≤ 1/2)
    (hEnv : Envelope5 a L B₀ (Roots.root (1-L/2))) :
    SharpSectorBound5 a U L B₀ := by
  let s := Roots.root (1-L/2)
  have hss : 2*s^2=2-L := by
    have hpos : (0:ℝ)≤1-L/2 := by rw [hL]; nlinarith [sq_nonneg a]
    unfold s
    rw [Roots.sq _ hpos]
    ring
  obtain ⟨bulk,low⟩ := hEnv
  intro x y w hs hle
  let q := Geometry.qnorm x y
  let rq := Geometry.qreal x y
  let rr := Roots.root (PPT.Finite.Five.primitiveFactor q)
  let J := primitiveChord5 rq
  let W := q*J*rr
  have hd : 0<Geometry.denominator x y := hs.base.1
  have hq0 : 0≤q := div_nonneg hs.base.2.1 hd.le
  obtain ⟨hphase,hreal⟩ := hs.phase_bound
  have hU0 : 0≤U := hs.radius.nn.trans hs.radius.le
  have hden : 0<2+U+2*a := by linarith [hs.pos]
  have hq1 : q<1 := hphase.trans_lt ((div_lt_iff₀ hden).2 (by linarith [hs.pos]))
  have hqGap : -1<rq := ((lt_div_iff₀ hden).2 (by linarith [hs.pos])).trans_le hreal
  have hp0 : 0≤PPT.Finite.Five.primitiveFactor q := by
    unfold PPT.Finite.Five.primitiveFactor
    exact div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
  have hSq : 2*(1-q)*rr^2=15+17*q := by
    unfold rr
    rw [Roots.sq _ hp0]
    unfold PPT.Finite.Five.primitiveFactor
    field_simp [sub_ne_zero.mpr hq1.ne.symm]
  have hD : PPT.D5.Primitive.geometricD x y=Geometry.denominator x y := by
    simp [PPT.D5.Primitive.geometricD,Geometry.denominator,pow_two]
  have hN : PPT.D5.Primitive.geometricN x y=Geometry.numerator x y := by
    simp [PPT.D5.Primitive.geometricN,Geometry.numerator,pow_two]
  have hqE : q*PPT.D5.Primitive.geometricD x y=PPT.D5.Primitive.geometricN x y := by
    rw [hD,hN]
    exact div_mul_cancel₀ _ hd.ne'
  have hrE : rq*PPT.D5.Primitive.geometricD x y=1-x^2-y := by
    rw [hD,pow_two]
    exact div_mul_cancel₀ _ hd.ne'
  have hJp (hx : 0≤rq) : 3*(1+rq)*J=3+rq := by
    unfold J primitiveChord5
    rw [ite_eq_left hx]
    field_simp [show 1+rq≠0 by linarith]
    ring
  have hJn (hx : rq<0) : (1+rq)*J=1 := by
    unfold J primitiveChord5
    rw [ite_eq_right (not_le_of_gt hx)]
    exact mul_inv_cancel₀ (by linarith)
  have hnn := primitiveChord_nn5 hqGap
  have hcert := PPT.D5.Primitive.primitive_certificate
    (a := a) (s := s) (L := L) (x := x) (y2 := y) (u := w) (ell := Geometry.defect x y w)
    (q := q) (rq := rq) (r := rr) (J := J) (W := W) (B0 := B₀)
    ha1 ha2 hs.real hL (Roots.nn _) hss hs.imaginary hs.radius.nn
    (by linarith [hs.radius.le]) (by simpa only [pow_two] using hs.disk)
    (by simp [Geometry.defect,pow_two]) hle hq0 hqE hrE
    (Roots.nn _) hSq hnn (mul_nonneg (mul_nonneg hq0 hnn) (Roots.nn _))
    hJp hJn (le_refl _) hB0 bulk (low x hs.real)
  change W≤B₀*Geometry.defect x y w+w^2/4
  linarith

/-- Sharp one-mode bound for a validated table entry. -/
theorem sharp_sector_of_table5 {i : Nat} {b : Rat} {U : ℝ} (h : primitiveTable i=some b)
    (hu : U ≤ 1/2) :
    SharpSectorBound5 (ev (frac i)) U (ev (primL (frac i))) (ev b) := by
  obtain ⟨hl,hh,hB⟩ := primitive_table_data5 h
  have H1 := ev_le (R:=ℝ) hl
  have H2 := ev_le (R:=ℝ) hh
  have H3 := ev_le (R:=ℝ) hB
  rw [ev_div,ev1,ev4] at H1
  rw [ev_div,ev7,ev10] at H2
  rw [ev_div,ev7,ev16] at H3
  apply sharp_sector_of_envelope5 (by linarith) (by linarith) ?_ (by linarith)
    hu (table_envelope5 h)
  simp [primL,ev_sub,ev_mul,ev1,pow_two]

#print axioms sharp_sector_of_envelope5
#print axioms sharp_sector_of_table5
end
end PPT.Concrete


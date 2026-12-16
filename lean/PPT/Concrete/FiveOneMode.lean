import PPT.Concrete.HeadSum
import PPT.Five.HeadCore

/-! The sharper leading cost of one dimension-five spectral mode. -/
namespace PPT.Concrete
open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Singular PPT.Analytic TestMean
open PPT.Five (angularCost axisU axisEnd axis_modes angularCost_mono)
open scoped ComplexOrder ComplexConjugate BigOperators
noncomputable section

def modeDefect5 (z : ℂ) : ℝ := 1-(magnitude z.re)^2+z.im^2
def modeLoss5 (z : ℂ) : ℝ := 1-Complex.normSq z
def modeCost5 (a : ℝ) (z : ℂ) : ℝ := angularCost a (axisEnd (modeDefect5 z))

private theorem mode_defect_identity (z : ℂ) :
    1-(modeDefect5 z+modeLoss5 z)/2 = (magnitude z.re)^2 := by
  unfold modeDefect5 modeLoss5
  rw [Complex.normSq_apply,(magnitude_laws _).2.2.2.1]
  ring

private theorem mode_re_pos {e : Bool} {z : ℂ}
    (hz : Angles.Side complexCoordinates e z) : 0 < magnitude z.re := by
  rw [real_magnitude]
  apply abs_pos.mpr
  cases e
  · exact hz.ne
  · exact hz.ne'

theorem mode_loss_nonneg {z : ℂ} (hu : Complex.normSq z≤1) : 0≤modeLoss5 z :=
  sub_nonneg.mpr hu

theorem mode_loss_le_defect (z : ℂ) : modeLoss5 z ≤ modeDefect5 z := by
  unfold modeLoss5 modeDefect5
  rw [Complex.normSq_apply,(magnitude_laws _).2.2.2.1]
  nlinarith [sq_nonneg z.im]

variable {Θ : Type} {E : PPT.Bridge.Exchange.Average Θ ℂ} (A : Angles E)
variable {e : Bool} {z : ℂ} (hz : Angles.Side complexCoordinates e z)

theorem one_mode_cost5 (a : ℝ) (hu : Complex.normSq z≤1) (hl : modeDefect5 z<1) :
    headEnergy complexCoordinates.toReadout (headFirst A complexCoordinates realArch hz)
      (headSecond A complexCoordinates realArch hz) a 0 =
      angularCost a (axisU (modeDefect5 z) (modeLoss5 z)) := by
  let l := modeDefect5 z
  let h := modeLoss5 z
  let t := magnitude z.re
  let u := axisU l h
  let b := rms complexCoordinates.toReadout E (A.centered z)
  let v := Complex.normSq (cayley (eps e*z))
  have ht0 : 0<t := mode_re_pos hz
  have ht1 : 1-(l+h)/2=t^2 := mode_defect_identity z
  have hroot : PPT.Finite.Roots.root (1-(l+h)/2)=t := by
    change Real.sqrt _ = t
    rw [ht1,Real.sqrt_sq ht0.le]
  have hU1 : 1 ≤ u := (axis_modes (mode_loss_nonneg hu) (mode_loss_le_defect z) hl).1
  have htw : (2*t)*u=2-h := by
    unfold u axisU
    rw [hroot,mul_div_cancel₀ _ (by positivity : 2*t≠0)]
  have hre : e=positiveSide z.re := by
    cases e
    · simpa [Angles.Side,complexCoordinates,positiveSide] using hz.le
    · simpa [Angles.Side,complexCoordinates,positiveSide] using hz
  have hv : v=(u-1)/(u+1) := by
    unfold v
    rw [hre,(signed_cayley_coords z).1]
    unfold PPT.Finite.Geometry.qnorm PPT.Finite.Geometry.numerator PPT.Finite.Geometry.denominator
    change (1+t*t+z.im^2-2*t)/(1+t*t+z.im^2+2*t)=(u-1)/(u+1)
    have hnt : 1+t*t+z.im^2=2-h := by
      unfold h modeLoss5 t
      rw [← pow_two,(magnitude_laws _).2.2.2.1,Complex.normSq_apply]
      ring
    rw [hnt,← htw]
    field_simp [show 0<u+1 by linarith]
  have hm := A.mode_value complexCoordinates realArch hz
  rw [show ∀ x : ℂ, complexCoordinates.re (PPT.Trace.sq x)=Complex.normSq x from fun x => by
    change (PPT.Trace.sq x).re = _
    rw [square_complex,Complex.ofReal_re]] at hm
  change 2*t^3*b^2=(2*l-2*h+h^2)*(2-h) at hm
  have hb : b^2=4*u*(u^2-1) := by
    apply mul_left_cancel₀ (show 2*t^3≠0 by positivity)
    rw [hm,show 2*l-2*h+h^2=(2-h)^2-4*t^2 by nlinarith]
    rw [← htw]
    ring
  rw [single_head_energy A hz]
  change damping a v*b^2=angularCost a u
  rw [hv,hb]
  unfold damping angularCost
  have hUp : 0<u := by linarith
  have hden : 1+(u-1)/(u+1)=2*u/(u+1) := by
    field_simp [show 0<u+1 by linarith]
    ring
  rw [hden]
  field_simp
  ring

theorem one_mode_partial5 (a : ℝ) (ha : 0≤a) (ha' : a≤4)
    (hu : Complex.normSq z≤1) (hl : modeDefect5 z<1) (N : Nat) :
    headPartial complexCoordinates.toReadout (headFirst A complexCoordinates realArch hz) a N ≤ modeCost5 a z := by
  have hm := head_partial_le_energy complexCoordinates.toReadout (headFirst A complexCoordinates realArch hz)
    (headSecond A complexCoordinates realArch hz) realArch (head_exact_relation A complexCoordinates realArch hz)
    ha ha' (head_first_decay A complexCoordinates realArch hz) N
  rw [one_mode_cost5 A hz a hu hl] at hm
  have hh := axis_modes (mode_loss_nonneg hu) (mode_loss_le_defect z) hl
  exact hm.trans (angularCost_mono hh.1 hh.2 (le_refl a) ha').2

end
end PPT.Concrete


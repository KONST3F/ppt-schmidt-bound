import PPT.Concrete.SignedBoundary

namespace PPT.Concrete

open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section

/-- All the shifted-disk estimates are unconditional over the usual
complex field. The independent leading and determinant cost estimates
are explicitly separated in this finite-dimensional entry point. -/
theorem finite_complex_angular_exclusion {Θ : Type} {n m : Nat}
    (H : BalancedInput ℂ ℝ Θ n m) (A : Angles H.E)
    (hcoord : H.coord=complexCoordinates)
    (hd : 6≤n) (hd' : n≤31)
    (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹)
    (hh : HeadTest H (H.turn A.c A.q)) (hw : RestTest H)
    (hdet : DeterminantTest H (H.mixed (H.turn A.c A.q)-17/10*H.tail)) : False := by
  have hc : Complete H.coord := hcoord.symm ▸ concrete_complete
  apply finite_uniform_exclusion H A realArch hd hd' hc hr hh hw hdet
  intro B _
  let D : CMat n := H.Y 0
  let V : CMat n := H.V
  let W : CMat n := H.W
  have hinv : (PPT.Trace.mul (PPT.Frame.fin n) W V : CMat n) =
      (PPT.Singular.eye n ℂ : CMat n) := H.inverse
  have hWV : W*V=1 := (mul_mathlib W V).symm.trans (hinv.trans eye_mathlib)
  let P : CMat n := PPT.Bridge.Exchange.diagonal H.z
  let Z : CMat n := PPT.Trace.mul (PPT.Frame.fin n) P W
  have hZ : Z=Matrix.diagonal H.z*W := by
    change (PPT.Trace.mul (PPT.Frame.fin n) P W : CMat n) = _
    exact (mul_mathlib P W).trans
      (congrArg (fun X : CMat n => X*W) (diag_mathlib H.z))
  have hlead : D=(PPT.Trace.mul (PPT.Frame.fin n) V Z : CMat n) := H.leading
  have hD : D=V*Matrix.diagonal H.z*W := hlead.trans ((mul_mathlib V Z).trans
    ((congrArg (fun X : CMat n => V*X) hZ).trans (mul_assoc _ _ _).symm))
  unfold matrixModes BalancedInput.side
  rw [hcoord]
  exact signed_uniform_support D B V W H.z (by omega) hWV hD

end
end PPT.Concrete

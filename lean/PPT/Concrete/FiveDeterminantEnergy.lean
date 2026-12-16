import PPT.Concrete.FiveDeterminantBudget
import PPT.Concrete.FiveEnergy

namespace PPT.Concrete.FiveParameters
open PPT.Inertia
noncomputable section
variable {P : NormalizedPencil 5}

theorem tail5_of_measured (S : FiveParameters P) (h : S.balanced.TailBound) :
    S.balanced.rest ≤ PPT.Five.tail5 S.controls.β
       (PPT.Finite.moment (1-S.controls.δ) (PPT.Finite.Roots.root (1-S.controls.δ))) := by
  have ha : 0<1-S.controls.δ := by linarith [S.controls.delta.2]
  have hs : 0<Real.sqrt (1-S.controls.δ) := Real.sqrt_pos.mpr ha
  have hM : 0≤PPT.Finite.moment (1-S.controls.δ) (Real.sqrt (1-S.controls.δ)) := by
    unfold PPT.Finite.moment
    positivity
  unfold BalancedInput.TailBound at h
  rw [S.balanced_beta,S.balanced_alpha] at h
  have hE : (rootMoment (1-S.controls.δ))^2 = PPT.Finite.moment (1-S.controls.δ) (Real.sqrt (1-S.controls.δ)) :=
    Real.sq_sqrt hM
  rw [hE] at h
  unfold PPT.Five.tail5
  change _ ≤ (739/100:ℝ)*S.controls.β*S.controls.β*
    PPT.Finite.moment (1-S.controls.δ) (Real.sqrt (1-S.controls.δ))
  linarith only [h]

theorem determinant_witness5_from_energy (S : FiveParameters P) (hv : S.v=1) (z : ℝ)
    (hhead : S.balanced.derivative S.angleTurn ≤ z+
      PPT.Five.weight5 S.controls.β*(S.balanced.T-S.balanced.J))
    (htail : S.balanced.TailBound)
    (hgain : PPT.Five.gain5 S.controls.β (PPT.Finite.Roots.root (1-S.controls.δ)) ≤
      (2*S.balanced.β-S.balanced.β^2)*S.balanced.gain S.angleTurn)
    (hmixed : S.balanced.mixed S.turn ≤ S.controls.β*S.actualDetPrice5) :
    PPT.Five.DetWitness5 (hv ▸ S.controls) z P.r5 :=
  S.determinant_witness5_of_mixed hv z (S.room_bound hv z hhead (S.tail5_of_measured htail) hgain)
    hmixed

end
end PPT.Concrete.FiveParameters

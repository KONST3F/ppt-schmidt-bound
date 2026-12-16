import PPT.Concrete.FiveDeterminantEnergy
import PPT.Concrete.FiveGain
import PPT.Five.PhysicalFirst
import PPT.Five.Assembly

/-! The two d=5 mixed measurements are identical; both certificate
branches are constructed from the same weighted matrix family. -/
namespace PPT.Concrete.FiveParameters
open PPT.Finite.Phase PPT.Inertia PPT.Bridge.Exchange
noncomputable section
variable {P : NormalizedPencil 5}

theorem mixedWeighted5_exact (S : FiveParameters P) :
    S.mixedWeighted5 = S.balanced.mixed S.turn-(3/2)*S.balanced.tail := by
  let H := S.balanced
  let A := H.A
  let Z : ℝ → PPT.Singular.Matrix 5 ℂ := S.turn
  let Y : Fin (P.m+1)→PPT.Singular.Matrix 5 ℂ := P.Y
  let J := (List.finRange P.m).map Fin.succ
  let w := PPT.Inertia.weight complexCoordinates.toReadout P.a
  have hm : H.mixed Z = (1/((5:Nat):ℝ))^2*
      PPT.Analytic.total J (fun i=>w i*meanSquare complexCoordinates H.E (product A Z) (Y i)) := by
    unfold BalancedInput.mixed mean BalancedInput.X mixedRow tailProducts weightedTail
    simp only [sample_mixed]
    change (1/((5:Nat):ℝ))^2*complexCoordinates.re (H.E.eval (fun t =>
      PPT.total J (fun i => PPT.Trace.sq (P.a i)*PPT.Trace.sq (center (product A Z t) (Y i))))) = _
    exact congrArg (fun x : ℝ => (1/((5:Nat):ℝ))^2*x) (average_weight complexCoordinates H.E (product A Z) P.a Y J)
  have ht : H.tail = (1/((5:Nat):ℝ))^2*
      PPT.Analytic.total J (fun i=>w i*meanSquare complexCoordinates H.E A (Y i)) := by
    unfold BalancedInput.tail tailTrace measuredTrace traceScore weightedTail
    simp only [sample_trace]
    change (1/((5:Nat):ℝ))^2*complexCoordinates.re (H.E.eval (fun t =>
      PPT.total J (fun i => PPT.Trace.sq (P.a i)*PPT.Trace.sq (center (A t) (Y i))))) = _
    exact congrArg (fun x : ℝ => (1/((5:Nat):ℝ))^2*x) (average_weight complexCoordinates H.E A P.a Y J)
  change S.mixedWeighted5 = H.mixed Z-(3/2)*H.tail
  rw [hm,ht]
  unfold mixedWeighted5 PPT.Finite.Five.mixedPayoff5
  rw [← PPT.Analytic.total_scale,← PPT.Analytic.total_scale,← PPT.Analytic.total_scale,← PPT.Analytic.total_sub]
  apply congrArg (PPT.Analytic.total _)
  funext i
  change w i*((1/((5:Nat):ℝ))^2*(meanSquare complexCoordinates H.E (product A Z) (Y i)-
    3/2*meanSquare complexCoordinates H.E A (Y i))) =
      (1/((5:Nat):ℝ))^2*(w i*meanSquare complexCoordinates H.E (product A Z) (Y i))-
      3/2*((1/((5:Nat):ℝ))^2*(w i*meanSquare complexCoordinates H.E A (Y i)))
  ring

private theorem controls_transport5 {v u : Nat} (h : v=u) (C : PPT.Five.Controls ℝ v) :
    let D : PPT.Five.Controls ℝ u := h ▸ C
    D.β=C.β ∧ D.δ=C.δ ∧ D.x=C.x ∧ D.t=C.t := by
  cases h
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem spectral_witness5_from_actual (S : FiveParameters P) (hv : S.v=1) (z : ℝ)
    (hh : PPT.Five.HeadWitness (PPT.Five.weight5 S.controls.β) S.controls.δ z)
    (hhead : S.balanced.derivative S.angleTurn ≤ z+
      PPT.Five.weight5 S.controls.β*(S.balanced.T-S.balanced.J))
    (htail : S.balanced.TailBound)
    (hmixed : S.balanced.mixed S.turn ≤ S.controls.β*S.actualDetPrice5) :
    PPT.Five.SpectralWitness5 (hv ▸ S.controls) := by
  let D : PPT.Five.Controls ℝ 1 := hv ▸ S.controls
  obtain ⟨hb,hδ,hx,ht⟩ := controls_transport5 hv S.controls
  have hroom := S.room_bound hv z hhead (S.tail5_of_measured htail) S.gain_lower
  change PPT.Five.room5 D z ≤ 2*(S.balanced.mixed S.turn-(3/2)*S.balanced.tail) at hroom
  have hroom' : PPT.Five.room5 D z ≤ 2*S.mixedWeighted5 := by rw [S.mixedWeighted5_exact]; exact hroom
  obtain ⟨W,C,hF⟩ := S.first_witness5 D hb hδ hx ht z hroom'
  have hD := S.determinant_witness5_of_mixed hv z hroom hmixed
  refine ⟨⟨z,P.r5,W,C,?_,hD,hF⟩⟩
  change PPT.Five.HeadWitness (PPT.Five.weight5 D.β) D.δ z
  rw [hb,hδ]
  exact hh


end
end PPT.Concrete.FiveParameters

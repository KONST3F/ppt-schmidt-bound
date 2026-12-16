
import PPT.Five.CenterAggregate
import PPT.Five.SharpLetter
import PPT.Five.Wave
import PPT.Concrete.FiveAngular
import PPT.Finite.PhaseInterface

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Finite.Geometry
open PPT.Five
open PPT.Analytic PPT.Bridge.Exchange TestMean PPT.Trace

noncomputable section
set_option maxHeartbeats 1500000

variable {P : NormalizedPencil 5}

def coeffChart5 (E : Average ℝ ℂ) (A A' : ℝ → PPT.Singular.Matrix 5 ℂ) (j : Phase.Term 5) : ℝ :=
  (1/((5:Nat):ℝ))^2*(channel complexCoordinates E A' j - 3/2*channel complexCoordinates E A j)

theorem mixed_expansion5 (E : Average ℝ ℂ) (A A' : ℝ → PPT.Singular.Matrix 5 ℂ) (B : PPT.Singular.Matrix 5 ℂ) :
    PPT.Finite.Five.mixedPayoff5 complexCoordinates E A A' B =
      payoff complexCoordinates (grid 5) (coeffChart5 E A A') Prod.fst leftTest rightTest B := by
  unfold PPT.Finite.Five.mixedPayoff5
  rw [mean_square_expansion complexCoordinates concrete_complete,
    mean_square_expansion complexCoordinates concrete_complete]
  unfold payoff
  rw [← PPT.Analytic.total_scale,← PPT.Analytic.total_sub,← PPT.Analytic.total_scale]
  apply congrArg (PPT.Analytic.total _)
  funext j
  unfold coeffChart5
  ring

/-- Trace budget after removing the leading letter. The use of t stops
    us from weakening the geometric center by the surplus cap. -/
theorem FiveParameters.tail_trace5 (S : FiveParameters P) :
    let w := PPT.Inertia.weight complexCoordinates.toReadout P.a
    PPT.Analytic.total ((List.finRange P.m).map Fin.succ) (fun i => w i*Phase.norm (traceValue complexCoordinates P.Y i))
      ≤ (1-S.controls.β)*traceResid S.controls := by
  let L := complexCoordinates.toReadout
  let w := PPT.Inertia.weight L P.a
  let F := List.finRange (P.m+1)
  have he : P.t5 = PPT.Analytic.total F (fun i => w i * Phase.norm (traceValue complexCoordinates P.Y i)) := by
    change L.re (PPT.total F (fun i => PPT.Trace.sq (tr (PPT.Frame.fin 5) (P.X5 i)))) = _
    rw [L.total_real]
    apply congrArg (PPT.Analytic.total F)
    funext i
    have hs : tr (PPT.Frame.fin 5) (P.X5 i) = P.a i*tr (PPT.Frame.fin 5) (P.Y i) :=
      PPT.Inertia.tr_smul _ _ _
    rw [hs,L.sq_product]
    change w i * complexCoordinates.re (PPT.Trace.sq (tr (PPT.Frame.fin 5) (P.Y i))) = _
    rw [complexCoordinates.norm]
    rfl
  unfold F at he
  rw [List.finRange_succ] at he
  rw [PPT.Analytic.total_cons (0:Fin (P.m+1)) ((List.finRange P.m).map Fin.succ)
    (fun i => w i*Phase.norm (traceValue complexCoordinates P.Y i))] at he
  change _ ≤ (1-S.controls.β)*traceResid S.controls
  have hb : (0:ℝ)<1-S.controls.β := by linarith [S.controls.beta.2]
  have hW : w 0 = 1-S.controls.β := by rw [S.beta_eq]; change w 0=1-(1-w 0); ring
  have hx : S.controls.x^2 ≤ Phase.norm (traceValue complexCoordinates P.Y 0) := by
    rw [S.real_eq]
    change (magnitude (tr (PPT.Frame.fin 5) (P.Y 0)).re)^2≤_
    rw [(magnitude_laws _).2.2.2.1]
    exact le_add_of_nonneg_right (sq_nonneg ((tr (PPT.Frame.fin 5) (P.Y 0)).im))
  unfold traceResid m2
  field_simp [hb.ne']
  rw [S.trace_eq]
  rw [hW] at he
  have hx' := mul_le_mul_of_nonneg_left hx hb.le
  linarith

/-- The row computation for the cross centers does not require the
    d≥6 threshold of the old interval certificate. -/
theorem center_energy5
    (Y : Fin (m+1) → PPT.Singular.Matrix 5 ℂ) (disk : DiskTest Y) (alg : EigenvalueExists ℂ) :
    PPT.Analytic.total ((List.finRange m).map Fin.succ) (fun i => Phase.norm (centerValue complexCoordinates Y i)) ≤
      majorK5 (PPT.Inertia.defect complexCoordinates (Y 0)) := by
  let L := complexCoordinates.toReadout
  let ξ : ℝ := 1/5
  have hx : ((5:Nat):ℝ)*ξ=1 := by norm_num [ξ]
  have hp : 0<ξ := by norm_num [ξ]
  have he := (normalized_rows L alg Y disk hx hp).contract 0 (List.mem_finRange _)
  have heq (i : Fin (m+1)) :
      PPT.Inertia.rows L ξ Y 0 i = ξ^2 * Phase.norm (centerValue complexCoordinates Y i) := by
    unfold PPT.Inertia.rows
    rw [complexCoordinates.norm]
    rfl
  change PPT.Analytic.total (List.finRange (m+1)) (PPT.Inertia.rows L ξ Y 0) ≤ 1 at he
  have hh : PPT.Analytic.total (List.finRange (m+1)) (fun i => Phase.norm (centerValue complexCoordinates Y i)) ≤ 25 := by
    rw [funext heq] at he
    rw [PPT.Analytic.total_scale (List.finRange (m+1)) (ξ^2)
      (fun i => Phase.norm (centerValue complexCoordinates Y i))] at he
    norm_num [ξ] at he
    linarith
  rw [List.finRange_succ] at hh
  rw [PPT.Analytic.total_cons (0:Fin (m+1)) ((List.finRange m).map Fin.succ)
    (fun i => Phase.norm (centerValue complexCoordinates Y i))] at hh
  have h0 : L.re (traceSq (Y 0))^2 ≤ Phase.norm (centerValue complexCoordinates Y 0) := by
    simp only [Phase.norm,centerValue,traceRow,traceSq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  unfold majorK5 PPT.Inertia.defect
  norm_num
  nlinarith

def FiveParameters.mixedWeighted5 (S : FiveParameters P) : ℝ :=
  let A := S.balanced.A
  let A' := Phase.product A (S.balanced.turn cosAngle sinAngle)
  PPT.Analytic.total ((List.finRange P.m).map Fin.succ)
    (fun i => PPT.Inertia.weight complexCoordinates.toReadout P.a i *
      PPT.Finite.Five.mixedPayoff5 complexCoordinates S.balanced.E A A' (P.Y i))

theorem FiveParameters.first_witness5 (S : FiveParameters P)
    (s : Controls ℝ 1) (hβ : s.β=S.controls.β) (hδ : s.δ=S.controls.δ)
    (hx : s.x=S.controls.x) (ht : s.t=S.controls.t)
    (z : ℝ) (hp : room5 s z ≤ 2*S.mixedWeighted5) :
    ∃ W C, FirstWitness5 s z W C := by
  let J := (List.finRange P.m).map Fin.succ
  let wt := PPT.Inertia.weight complexCoordinates.toReadout P.a
  let trv := traceValue complexCoordinates P.Y
  have hw (i : Fin (P.m+1)) (_ : i∈J) : 0≤wt i :=
    complexCoordinates.pos _ (PPT.Hermitian.cone_norm _)
  have hβs : PPT.Analytic.total J wt=s.β := by
    have H := P.weight_one
    rw [List.finRange_succ,PPT.Analytic.total_cons] at H
    rw [hβ,S.beta_eq,NormalizedPencil.β5]
    change wt 0+PPT.Analytic.total J wt=1 at H
    linarith
  have hTrace : PPT.Analytic.total J (fun i => wt i*Phase.norm (trv i)) ≤ (1-s.β)*traceResid s := by
    have H := S.tail_trace5
    unfold traceResid m2 at H ⊢
    convert H using 1
    rw [hβ,ht,hx]
  obtain ⟨R,u,hu,hRu,hRx,hMix⟩ :=
    balanced_tail (D:=(5:ℝ)) (E:=traceResid s) hw hβs.le hTrace
      (unit_trace_cap complexCoordinates complex_eigenvalue_exists P.Y P.disk)
  let YB (j : Fin R.length) : PPT.Singular.Matrix 5 ℂ := Classical.choose
    (observed_matrix complexCoordinates concrete_complete P.Y (R.get j) ((hRx _ (R.get_mem j)).1))
  have hYB (j : Fin R.length) := Classical.choose_spec
    (observed_matrix complexCoordinates concrete_complete P.Y (R.get j) ((hRx _ (R.get_mem j)).1))
  let t (j : Fin R.length) := (tr (PPT.Frame.fin 5) (YB j))
  let c (j : Fin R.length) := center (P.Y 0) (YB j)
  let A := S.balanced.A
  let A' := Phase.product A (S.balanced.turn cosAngle sinAngle)
  let H (j : Fin R.length) := PPT.Finite.Five.mixedPayoff5 complexCoordinates S.balanced.E A A' (YB j)
  let x₀ := (tr (PPT.Frame.fin 5) (P.Y 0)).re
  let trU (j : Fin R.length) := observation J (R.get j) trv
  have hU (j : Fin R.length) : read complexCoordinates (t j)=trU j := (hYB j).2.1
  have hX : x₀^2=s.x^2 := by
    rw [hx,S.real_eq]
    exact ((magnitude_laws x₀).2.2.2.1).symm
  have hδeq : s.δ = PPT.Inertia.defect complexCoordinates (P.Y 0) := hδ.trans S.delta_eq
  have hTrEach (j : Fin R.length) :
      sqNorm (t j).re (t j).im≤trimT5 s*trimT5 s := by
    have H : Phase.norm (trU j) ≤ (tailT (5:ℝ) s.β (traceResid s))^2 := (hRx _ (R.get_mem j)).2
    rw [← hU] at H
    have hT : tailT (5:ℝ) s.β (traceResid s) = trimT5 s := by
      unfold tailT trimT5; rfl
    rw [hT,pow_two] at H
    exact H
  have hK (j : Fin R.length) : sqNorm (c j).re (c j).im≤majorK5 s.δ := by
    have H := observation_bound J (centerValue complexCoordinates P.Y) (R.get j) ((hRx _ (R.get_mem j)).1)
    have hM := center_energy5 P.Y P.disk complex_eigenvalue_exists
    have hC := (hYB j).2.2 (P.Y 0)
    change read complexCoordinates (c j)=observation J (R.get j) (centerValue complexCoordinates P.Y) at hC
    rw [←hC] at H
    rw [hδeq]
    exact H.trans hM
  have hMoment : wNorm (List.finRange R.length) (fun _ : Fin R.length => u)
      (fun j => (t j).re) (fun j => (t j).im) ≤ (1-s.β)*traceResid s := by
    have h := hMix trv trv false
    have he (f : PPT.Finite.Phase.C ℝ) : pair false f f=Phase.norm f := by simp [pair,Phase.norm,pow_two]
    simp only [he] at h
    unfold wNorm
    have q : ∀ j : Fin R.length, sqNorm (t j).re (t j).im=Phase.norm (observation J (R.get j) trv) := by
      intro j
      change _ = Phase.norm (trU j)
      rw [←hU]
      rfl
    simp_rw [q]
    rw [total_index R (fun a => u*Phase.norm (observation J a trv)),h]
    exact hTrace
  let F := tested complexCoordinates P.Y (leftTest (n:=5))
  let G := tested complexCoordinates P.Y (rightTest (n:=5))
  let coeff := coeffChart5 S.balanced.E A A'
  have hEm (j : Fin R.length) : H j = energyAt J (grid 5) coeff Prod.fst F G (R.get j) := by
    exact (mixed_expansion5 S.balanced.E A A' (YB j)).trans
      (observed_payoff complexCoordinates P.Y _ coeff Prod.fst leftTest rightTest
        (R.get j) (YB j) (hYB j).2.2).symm
  have hEm' (i : Fin (P.m+1)) :
      PPT.Finite.Five.mixedPayoff5 complexCoordinates S.balanced.E A A' (P.Y i) =
        energy (grid 5) coeff Prod.fst F G i := by
    exact mixed_expansion5 S.balanced.E A A' (P.Y i)
  have hSum : PPT.Analytic.total (List.finRange R.length) (fun j => u*H j)=S.mixedWeighted5 := by
    change PPT.Analytic.total (List.finRange R.length) (fun j => u*H j) =
      PPT.Analytic.total J (fun i => wt i * PPT.Finite.Five.mixedPayoff5 complexCoordinates S.balanced.E A A' (P.Y i))
    simp only [hEm,hEm']
    rw [total_index _ (fun a => u*energyAt J (grid 5) coeff Prod.fst F G a)]
    exact hMix.energy_sum _ _ _ _ _
  let D : FirstData5 s z (Fin R.length) := {
    letters := List.finRange R.length
    w := fun _ => u
    c := fun j => (c j).re
    e := fun j => (c j).im
    t := fun j => (t j).re
    t' := fun j => (t j).im
    H := H
    x₀ := x₀
    x₀sq := hX
    nonnegative := fun _ _ => hu
    totalW := (total_index R (fun _ => u)).trans hRu
    traceW := hMoment
    traceEach := fun j _ => hTrEach j
    chartK := fun j _ => hK j
    chartOdd := by
      intro j hj a b
      let r : ℂ := ⟨a,b⟩
      have hh := (hYB j).1.odd_bound P.disk complex_eigenvalue_exists (by decide : 5%2=1) r
      rw [complexCoordinates.norm] at hh
      rw [hδeq]
      change 1+sqNorm a b-(x₀+direction a b (t j).re (t j).im)^2 ≤
        PPT.Inertia.defect complexCoordinates (P.Y 0)+2*((5:Nat):ℝ)*sqNorm a b-2*direction a b (c j).re (c j).im at hh
      norm_num at hh
      linarith only [hh]
    avgPressure := by rw [hSum]; exact hp
    eachEstimate := by
      intro i b hB ρ U C hρ hmargin hU hUmax hC j hj
      let dd := matrixModes S.balanced (YB j)
      have hd : SharpUniform5 complexCoordinates (P.Y 0) (YB j) dd :=
        signed_uniform_support5 (P.Y 0) (YB j) P.V P.W P.z (by decide)
          P.invertibleW P.conjugate
      have hpar (M : ℝ) (hm : ∀ N, PPT.Finite.Five.combined N dd ≤ M) :
          H j*((5:Nat):ℝ)^2≤M :=
        PPT.Finite.Five.matrix_parseval5 S.balanced ordinaryAngles realArch (by norm_num)
          S.signed_side (by intro a b; rfl) (YB j) M hm
      rw [hδeq] at hmargin ⊢
      exact first_letter_sharp5 P.Y (hYB j).1 P.disk complex_eigenvalue_exists dd
        hpar hd hB hρ hmargin hU hUmax (hC j hj) }
  exact D.witness

#print axioms FiveParameters.tail_trace5
#print axioms center_energy5
#print axioms FiveParameters.first_witness5
end
end PPT.Concrete


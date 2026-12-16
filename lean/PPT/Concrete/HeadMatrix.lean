import PPT.Concrete.HeadSum
import PPT.Trace

/-!
# Concrete leading estimate and finite exclusion

The centered variance is precisely the trace excess less the stationary
sign-count term. Combining the actual angular series with the narrow-band
packing yields the full finite-dimensional head inequality.
-/

namespace PPT.Concrete
open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Bridge.ResolventCount PPT.Singular PPT.Analytic PPT.Trace TestMean
open scoped BigOperators ComplexConjugate

noncomputable section

theorem average_fin_add {Θ : Type} {E : Average Θ ℂ} {I : Type} (S : Finset I) (f : Θ → I → ℂ) :
    E.eval (fun t => ∑ i ∈ S, f t i) = ∑ i ∈ S, E.eval (fun t => f t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,E.zero]
  | insert j S hj ih => simp only [Finset.sum_insert hj,E.add,ih]

theorem sign_sum_cast {n : Nat} (e : Fin n→Bool) :
    (∑ i, eps (e i)) = (plusCount e:ℂ)-(minusCount e:ℂ) := by
  have he := both_sum_signal (e := e) (f := fun q _=>eps q) (g := fun i=>eps (e i))
    (fun q i h=>by rw [h])
  rw [← he,Finset.sum_const,Finset.sum_const,signSet_false,signSet_true]
  simp [eps,signK,nsmul_eq_mul,sub_eq_add_neg,add_comm]

variable {Θ : Type} {n m : Nat} (H : BalancedInput ℂ ℝ Θ n m) (A : Angles H.E)
variable (hcoord : H.coord=complexCoordinates) (hd : 6≤n)
variable (hr : ∀ t i, H.r t i = (A.c t + A.q t*H.z i)⁻¹)

include hr in
theorem angle_trace_sum (t : Θ) : tr (PPT.Frame.fin n) (H.turn A.c A.q t) =
    ∑ i, A.rot (H.z i) t := by
  unfold BalancedInput.turn similar
  rw [conjugate_trace _ _ _ H.inverse,sigma_total,total_fin_C]
  apply Finset.sum_congr rfl
  intro i _
  unfold BalancedInput.rotatedValue Angles.rot Angles.res
  rw [hr]

include hcoord hd hr

theorem centered_trace_energy :
    H.T-H.J = (1/(n:ℝ))^2*(mass H.E (fun t => ∑ i, (A.rot (H.z i) t-eps (H.side i)))).re := by
  let f := fun t => tr (PPT.Frame.fin n) (H.turn A.c A.q t)
  have he : H.E.eval f = ∑ i, eps (H.side i) := by
    unfold f
    simp only [angle_trace_sum H A hr,average_fin_add]
    apply Finset.sum_congr rfl
    intro i _
    have h := (A.scalar_moments H.coord realArch (H.sides hd i)).1
    exact h
  have hf : A.regular f := A.toTestMean.trace (H.rotated_test A hd hr)
  have hvar := avg_variance H.E A.unital f (A.star hf)
  have hvar' : mass H.E (fun t => ∑ i, (A.rot (H.z i) t-eps (H.side i))) =
      mass H.E f - PPT.Trace.sq (H.E.eval f) := by
    have hh (t) : (∑ i, (A.rot (H.z i) t-eps (H.side i))) = f t - H.E.eval f := by
      unfold f
      rw [Finset.sum_sub_distrib,he,angle_trace_sum H A hr]
    simpa only [mass,hh] using hvar
  rw [H.excess_trace hd _ (H.canonical_rotation hd A.c A.q A.hc A.hq A.ht hr),
    BalancedInput.J, hvar',he,sign_sum_cast]
  unfold mean traceMass
  rw [hcoord]
  have hc' : PPT.Trace.sq ((plusCount H.side:ℂ)-(minusCount H.side:ℂ)) =
      (((plusCount H.side:ℝ)-(minusCount H.side:ℝ))^2:ℝ) := by
    rw [show (plusCount H.side:ℂ)-(minusCount H.side:ℂ) =
      (((plusCount H.side:ℝ)-(minusCount H.side:ℝ)):ℝ) by norm_cast,square_complex]
    congr 1
    rw [Complex.normSq_ofReal,pow_two]
  change ((1/(n:ℝ))^2)*(mass H.E f).re - _ =
    (1/(n:ℝ))^2*(mass H.E f - PPT.Trace.sq ((plusCount H.side:ℂ)-(minusCount H.side:ℂ))).re
  rw [hc',Complex.sub_re,Complex.ofReal_re]
  ring

theorem centered_derivative_energy :
    H.derivative (H.turn A.c A.q) =
      (1/(n:ℝ))^2*(mass H.E (fun t=>∑ i, A.centered (H.z i) t)).re := by
  rw [H.angular_centered A realArch hd hr]
  simp only [H.angular_mode_sum A hr,total_fin_C,mean,hcoord]
  rfl

theorem concrete_angular_head : HeadTest H (H.turn A.c A.q) := by
  intro v _ _ hv
  let a := PPT.Finite.weight (n:ℝ) H.β
  let δ := defect H.coord (H.Y 0)
  let p := count n v
  have hD : (6:ℝ)≤n := by exact_mod_cast hd
  have hD' : (0:ℝ)<n := by linarith
  have hs := leading_scalars H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
    H.normalized H.phase H.orientation
  have hα : 0 < H.α := hs.2.2.2.1
  have hδ1 : δ<1 := by unfold δ; unfold BalancedInput.α at hα; linarith
  have hrmin : (5:ℝ)/7 ≤ ratio (n:ℝ) := by
    unfold ratio
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb₀ : H.β≤2/7 := by
    have hh : ratio (n:ℝ)≤1-H.β := hs.2.1
    linarith
  have hb₁ : H.β≤1/5 := by
    by_contra! h
    have hh : ratio (n:ℝ)≤(1-H.β)^2+H.β^2 := hs.2.2.1
    nlinarith [mul_nonneg (show 0≤H.β-1/5 by linarith) (show 0≤(4:ℝ)/5-H.β by linarith)]
  have hw := weight_mono hD (le_refl H.β) hb₁
  have hz : ∀ i, Angles.Side complexCoordinates (H.side i) (H.z i) := by
    intro i
    have hh := H.sides hd i
    rwa [hcoord] at hh
  obtain ⟨he,ht,hq⟩ := diagonal_data _ H.V H.W H.z H.inverse H.leading
  have huz (i : Fin n) : Complex.normSq (H.z i) ≤ 1 := by
    have hnn := H.coord.pos _ (unit_disk H.Y H.disk 0 _ (he i))
    rw [hcoord] at hnn
    change 0 ≤ (1-PPT.Trace.sq (H.z i)).re at hnn
    rw [Complex.sub_re,Complex.one_re,square_complex,Complex.ofReal_re] at hnn
    linarith
  obtain ⟨_,_,_,hDk,_⟩ := signed_disk_given H.coord H.Y H.disk 0
    (show (n:ℝ)*(1/(n:ℝ))=1 by field_simp) H.z he ht hq
  have hδ : (∑ i : Fin n, (1-(magnitude (H.z i).re)^2+(H.z i).im^2))=δ := by
    have hh := hDk.2.2.1
    rw [hcoord,total_fin_R] at hh
    have hh' : δ=defect complexCoordinates (H.Y 0) := by unfold δ; rw [hcoord]
    rw [← hh',sub_sub_cancel] at hh
    exact hh
  have hp0 : 2≤p := by
    change 2≤(n+v)/2
    omega
  have hb := boundedHeadSum A hz hw.1.nn hw.2 hδ1 huz hδ hp0 (signSet_bound H.side hv)
  unfold bothEnergy at hb
  simp only [show bothEven A (firstSum A hz) 0 = (fun t => ∑ i, (A.rot (H.z i) t-eps (H.side i))) from
      funext (firstSignal A hz),
    show bothEven A (secondSum A hz) 0 = (fun t => ∑ i, A.centered (H.z i) t) from
      funext (secondSignal A hz)] at hb
  have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg (1/(n:ℝ)))
  rw [rawTotal_eq hD'] at hb'
  have hreduce : (1/(n:ℝ))^2 *
      ((n:ℝ)^2*rawHead (n:ℝ) (p:ℝ) δ (moment (1-δ) (Real.sqrt (1-δ))) *
        damping a (harmonic (1-δ))) =
      majorantHead (n:ℝ) (p:ℝ) H.β δ := by
    unfold majorantHead
    change _ = rawHead (n:ℝ) (p:ℝ) δ (moment (1-δ) (Real.sqrt (1-δ))) *
      damping a (harmonic (1-δ))
    field_simp
  rw [hreduce] at hb'
  rw [centered_derivative_energy H A hcoord hd hr,centered_trace_energy H A hcoord hd hr]
  simp only [show ∀ z : ℂ, complexCoordinates.re z=z.re from fun _=>rfl] at hb'
  unfold a δ p at *
  nlinarith only [hb']

/-- The measured leading estimate and all signed-disk tests have been
eliminated; only the tail and determinant moments still enter here. -/
theorem finite_complex_head_exclusion (hd' : n≤31)
    (hw : RestTest H)
    (hdet : DeterminantTest H (H.mixed (H.turn A.c A.q)-17/10*H.tail)) : False :=
  finite_complex_angular_exclusion H A hcoord hd hd' hr
    (concrete_angular_head H A hcoord hd hr) hw hdet


end
end PPT.Concrete

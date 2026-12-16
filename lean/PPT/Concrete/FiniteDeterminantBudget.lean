import PPT.Concrete.NormalizedFinite
import PPT.Concrete.CurveLinearBound

/-!
# Finite determinant trace budgets

The squared imaginary trace is bounded both by the diagonal defect and
by the difference between the squared trace budget and the squared real
trace. The upper endpoint of the finite certificate then follows by
monotonicity of the analytical price.
-/

namespace PPT.Concrete
open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Singular PPT.Analytic PPT.Trace TestMean
open scoped BigOperators ComplexConjugate

noncomputable section

variable {n : Nat}

theorem native_trace_compat (D : CMat n) :
    tr (PPT.Frame.fin n) D=D.trace := by
  change PPT.total (List.finRange n) (fun i=>D i i)=∑ i, D i i
  exact total_fin_C _

theorem concrete_traceMagnitude (D : CMat n) :
    traceMagnitude complexCoordinates D=‖D.trace/(n:ℂ)‖ := by
  unfold traceMagnitude
  rw [native_trace_compat,read_norm_square,norm_div,Complex.norm_natCast]
  change Real.sqrt ((1/(n:ℝ))^2*‖D.trace‖^2)=‖D.trace‖/(n:ℝ)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),Real.sqrt_sq (norm_nonneg _)]
  ring

theorem concrete_realTrace (D : CMat n) :
    realTrace complexCoordinates D=|D.trace.re| := by
  unfold realTrace
  rw [native_trace_compat]
  exact real_magnitude _

theorem concrete_imTrace (D : CMat n) :
    imTrace complexCoordinates D (1/(n:ℝ))=|(D.trace/(n:ℂ)).im| := by
  unfold imTrace
  rw [native_trace_compat]
  change (1/(n:ℝ))*magnitude D.trace.im = _
  rw [real_magnitude,Complex.div_natCast_im,abs_div,abs_of_nonneg (show (0:ℝ)≤n from Nat.cast_nonneg n)]
  ring

namespace NormalizedPencil

theorem concrete_scalar_trace (P : NormalizedPencil n) (hd : 6≤n) :
    let H := P.balanced hd
    let δ := defect H.coord (H.Y 0)
    let M := traceBudget (n:ℝ) H.β δ
    0≤H.β ∧ ‖P.meanLeading‖*(n:ℝ)≤M ∧ 2*|(P.meanLeading).im|^2≤δ*(1/(n:ℝ)) := by
  let H := P.balanced hd
  let D := P.Y 0
  let β := H.β
  let δ := defect complexCoordinates (P.Y 0)
  let ξ := 1/(n:ℝ)
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hD : (6:ℝ)≤n := by exact_mod_cast hd
  obtain ⟨hx,hξ,_,hc,_⟩ := reciprocal hD
  have hr : ratio (n:ℝ)*((n:ℝ)+1)=(n:ℝ)-1 := by unfold ratio; field_simp
  have h₀ : PPT.Inertia.weight complexCoordinates.toReadout P.a 0 = 1-β := by
    change PPT.Inertia.weight complexCoordinates.toReadout P.a 0 =
      1-(1-PPT.Inertia.weight complexCoordinates.toReadout P.a 0)
    ring
  have hsum := P.weight_one
  change PPT.Analytic.total (List.finRange (P.m+1))
    (PPT.Inertia.weight complexCoordinates.toReadout P.a) = (1:ℝ) at hsum
  rw [List.finRange_succ,PPT.Analytic.total_cons] at hsum
  have hb : PPT.Analytic.total ((List.finRange P.m).map Fin.succ)
      (PPT.Inertia.weight complexCoordinates.toReadout P.a) = β := by linarith
  have ht := PPT.Finite.Roots.sq (ξ^2*complexCoordinates.re (PPT.Trace.sq (tr (PPT.Frame.fin n) D)))
    (mul_nonneg (sq_nonneg _) (complexCoordinates.pos _ (PPT.Hermitian.cone_norm _)))
  have hp : WeightedPencil ξ (ratio (n:ℝ)) β (1-δ) (traceMagnitude complexCoordinates D) :=
    leading_estimates complexCoordinates.toReadout complex_eigenvalue_exists P.a P.Y P.ppt P.disk
      hx hξ hr hc.le ht P.maxWeight h₀ hb (leading_entry complexCoordinates _ P.phase hx)
  have hδε : δ≤(n:ℝ) := by
    unfold δ defect
    exact sub_le_self _ P.real
  obtain ⟨hβ,_,hM,_⟩ := scalar_controls hD hδε hp
  rw [concrete_traceMagnitude] at hM
  have hS := leading_scalars complexCoordinates complex_eigenvalue_exists P.a P.Y P.ppt P.disk hd
    P.maxWeight P.weight_one P.phase P.real
  have hI : 2*(imTrace complexCoordinates D ξ)^2 ≤ (1-(1-δ))*ξ :=
    hS.2.2.2.2.2.2.2.2
  rw [show ξ=1/(n:ℝ) by rfl,concrete_imTrace] at hI
  change 0≤β ∧ ‖D.trace/(n:ℂ)‖*(n:ℝ)≤traceBudget (n:ℝ) β δ ∧
    2*|(D.trace/(n:ℂ)).im|^2≤δ*ξ
  exact ⟨hβ.1,hM,by linarith⟩

theorem native_mixed_controls (P : NormalizedPencil n) (hd : 6≤n) :
    let H := P.balanced hd
    let δ := defect H.coord (H.Y 0)
    let M := traceBudget (n:ℝ) H.β δ
    let x := realTrace H.coord (H.Y 0)
    let r := mixedRadius (n:ℝ) (M*M-x*x) δ
    0≤H.β ∧ ‖P.meanLeading‖*(n:ℝ)≤M ∧ |(P.meanLeading).im|≤r := by
  let H := P.balanced hd
  let D := P.Y 0
  let δ := defect complexCoordinates D
  let M := traceBudget (n:ℝ) H.β δ
  let x := realTrace complexCoordinates D
  let r := mixedRadius (n:ℝ) (M*M-x*x) δ
  let μ := P.meanLeading
  have hD : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hM : 0≤M := PPT.Finite.Roots.nn _
  obtain ⟨hβ,hB,hI⟩ := P.concrete_scalar_trace hd
  change ‖μ‖*(n:ℝ)≤M at hB
  change 2*|μ.im|^2 ≤ δ*(1/(n:ℝ)) at hI
  have hnorm : ‖μ‖*(n:ℝ)=‖D.trace‖ := by
    unfold μ meanLeading
    change ‖D.trace/(n:ℂ)‖*(n:ℝ)=_
    rw [norm_div,Complex.norm_natCast,div_mul_cancel₀ _ hD.ne']
  have him : μ.im*(n:ℝ)=D.trace.im := by
    unfold μ meanLeading
    change (D.trace/(n:ℂ)).im*(n:ℝ)=_
    rw [Complex.div_natCast_im,div_mul_cancel₀ _ hD.ne']
  have hsq : ‖D.trace‖^2=(D.trace.re)^2+(D.trace.im)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hx : x^2=(D.trace.re)^2 := by unfold x; rw [concrete_realTrace,sq_abs]
  have hM2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm ▸ hB) 2
  have h1 : (μ.im*(n:ℝ))^2≤M*M-x*x := by
    rw [him]
    rw [hsq] at hM2
    nlinarith only [hM2,hx]
  have h2 : (μ.im)^2≤δ/(2*(n:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hI hD.le
    rw [show δ*(1/(n:ℝ))*(n:ℝ)=δ by field_simp] at hh
    nlinarith only [hh,sq_abs μ.im]
  change 0≤H.β ∧ ‖μ‖*(n:ℝ)≤M ∧ |μ.im|≤r
  refine ⟨hβ,hB,?_⟩
  unfold r mixedRadius
  rw [real_smaller]
  change _ ≤ min (Real.sqrt (M*M-x*x)/(n:ℝ)) (Real.sqrt (δ/(2*(n:ℝ))))
  apply le_min
  · rw [le_div_iff₀ hD]
    have hp : 0≤M*M-x*x := (sq_nonneg _).trans h1
    apply sumsq_le_root (by positivity) hp
    rwa [mul_pow,sq_abs,← mul_pow]
  · have hp : 0≤δ/(2*(n:ℝ)) := (sq_nonneg _).trans h2
    exact sumsq_le_root (abs_nonneg _) hp (by rwa [sq_abs])

def nativeMixedPrice (P : NormalizedPencil n) (hd : 6≤n) : ℝ :=
  let H := P.balanced hd
  let δ := defect H.coord (H.Y 0)
  let t := Real.sqrt H.α
  price n (majorJ (n:ℝ) |P.meanLeading.im| (moment H.α t) δ (‖P.meanLeading‖*(n:ℝ)) (Real.sqrt t))

theorem native_price_budget (P : NormalizedPencil n) (hd : 6≤n) :
    let H := P.balanced hd
    let δ := defect H.coord (H.Y 0)
    let M := traceBudget (n:ℝ) H.β δ
    let x := realTrace H.coord (H.Y 0)
    let r := mixedRadius (n:ℝ) (M*M-x*x) δ
    let t := Real.sqrt H.α
    P.nativeMixedPrice hd ≤ price n (majorJ (n:ℝ) r (moment H.α t) δ M (Real.sqrt t)) := by
  let H := P.balanced hd
  let δ := defect H.coord (H.Y 0)
  let M := traceBudget (n:ℝ) H.β δ
  let x := realTrace H.coord (H.Y 0)
  let r := mixedRadius (n:ℝ) (M*M-x*x) δ
  let t := Real.sqrt H.α
  have hn : (6:ℝ)≤n := by exact_mod_cast hd
  have ht : 0<t := Real.sqrt_pos.mpr (P.alpha_pos hd)
  have hDk := leading_scalars H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd
    H.largest H.normalized H.phase H.orientation
  have hα : 0<H.α := hDk.2.2.2.1
  have hα' : 1-δ≤1 := hDk.2.2.2.2.1
  have hδ : 0≤δ := by linarith
  have hK : 0≤moment H.α t := by unfold moment; positivity
  have hm := P.native_mixed_controls hd
  change P.nativeMixedPrice hd ≤ price n _
  unfold nativeMixedPrice
  apply price_mono hd
  unfold majorJ
  change Real.sqrt (moment H.α t*(1+11*|P.meanLeading.im| * |P.meanLeading.im|)) +
      (1+(14:ℝ)/5 * |P.meanLeading.im|)*((11:ℝ)/10*δ*Real.sqrt (moment H.α t)+
        2*(‖P.meanLeading‖*(n:ℝ))/(n:ℝ)/Real.sqrt t)^2/(n-2) ≤
    Real.sqrt (moment H.α t*(1+11*r*r)) +
      (1+(14:ℝ)/5*r)*((11:ℝ)/10*δ*Real.sqrt (moment H.α t)+2*M/(n:ℝ)/Real.sqrt t)^2/(n-2)
  have hM : 0≤M := PPT.Finite.Roots.nn _
  have hr : 0≤r := (abs_nonneg _).trans hm.2.2
  gcongr
  · exact hm.2.2
  · exact hm.2.2
  · linarith
  · exact hm.2.2
  · exact hm.2.1

theorem native_finite_determinant (P : NormalizedPencil n) (hd : 6≤n)
    (h : let H := P.balanced hd; H.mixed (P.turnNative hd) ≤ H.β*P.nativeMixedPrice hd) :
    P.FiniteDeterminantTest hd := by
  let H := P.balanced hd
  unfold FiniteDeterminantTest DeterminantTest
  have hβ := (P.native_mixed_controls hd).1
  have htail := (H.first_order hd).2.1
  have hm := mul_le_mul_of_nonneg_left (P.native_price_budget hd) hβ
  change H.mixed (P.turnNative hd) ≤ H.β*P.nativeMixedPrice hd at h
  simp only [show ∀ x : ℝ, PPT.Finite.Roots.root x=Real.sqrt x from fun _=>rfl]
  unfold H at h htail
  linarith only [h,hm,htail]

end NormalizedPencil

end
end PPT.Concrete

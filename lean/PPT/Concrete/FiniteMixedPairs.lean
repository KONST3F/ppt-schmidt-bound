import PPT.Concrete.FiniteDeterminantBudget
import PPT.Concrete.MixedWeighted

/-!
# Concrete mixed pair scores

The measured mixed term is exactly the finite sum of native pair
scores with the original normalized tail weights. This module
only aggregates pointwise or integrated bounds; it does not assume
any new positivity of the underlying angular average.
-/

namespace PPT.Concrete
open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Singular PPT.Analytic PPT.Trace TestMean
open scoped BigOperators ComplexConjugate

noncomputable section

variable {n : Nat}
namespace NormalizedPencil

def nativeMixedPair (P : NormalizedPencil n) (hd : 6≤n) (i : Fin (P.m+1)) (t : ℝ) :=
  resolventTracePair (P.resolventNative hd t) (turningMatrix (P.Y 0) t) (P.Y i)

theorem nativeMixedPair_continuous (P : NormalizedPencil n) (hd : 6≤n) (i : Fin (P.m+1)) :
    Continuous (P.nativeMixedPair hd i) := by
  have hR := P.resolvent_continuous hd
  have hL : Continuous (turningMatrix (P.Y 0)) := by unfold turningMatrix; fun_prop
  unfold nativeMixedPair resolventTracePair
  exact ((hR.mul hL).mul (hR.mul continuous_const)).matrix_trace

theorem nativeMixedPair_sq_continuous (P : NormalizedPencil n) (hd : 6≤n) (i : Fin (P.m+1)) :
    Continuous (fun t => Complex.normSq (P.nativeMixedPair hd i t)) := by
  simp only [Complex.normSq_eq_norm_sq]
  exact ((P.nativeMixedPair_continuous hd i).norm).pow 2

def nativePairScore (P : NormalizedPencil n) (hd : 6≤n) (i : Fin (P.m+1)) : ℝ :=
  (1/(n:ℝ))^2*avgReal (fun t=>Complex.normSq (P.nativeMixedPair hd i t))

theorem native_coupled (P : NormalizedPencil n) (hd : 6≤n) (i : Fin (P.m+1)) (t : ℝ) :
    let H := P.balanced hd
    coupling (P.turnNative hd t) (H.X t i) =
      (Complex.normSq (P.a i):ℂ)*(Complex.normSq (P.nativeMixedPair hd i t):ℂ) := by
  let R := P.resolventNative hd t
  let L := turningMatrix (P.Y 0) t
  let X : PPT.Singular.Matrix n ℂ := PPT.Trace.mul (PPT.Frame.fin n) (P.Y i) R
  let H := P.balanced hd
  let Z : PPT.Singular.Matrix n ℂ := P.turnNative hd t
  have ht : P.turnNative hd t=L*R := P.turn_eq hd t
  have hx : H.X t i=PPT.Inertia.smul (P.a i) X := PPT.Inertia.smul_mul _ _ _ _
  change coupling Z (H.X t i) = _
  rw [hx,coupling_comm _ (PPT.Inertia.smul _ _),coupled_left,coupling_comm,square_complex]
  unfold coupling traceMass
  let ZN : _root_.Matrix (Fin n) (Fin n) ℂ := P.turnNative hd t
  let XN : _root_.Matrix (Fin n) (Fin n) ℂ := P.Y i*R
  have hX : X=XN := mul_fin _ _
  have htr : tr (PPT.Frame.fin n) (PPT.Trace.mul (PPT.Frame.fin n) Z X) =
    (ZN*XN).trace := by
    exact (native_trace_compat _).trans (congrArg Matrix.trace
      ((congrArg (fun (W : CMat n) => PPT.Trace.mul (PPT.Frame.fin n) ZN W) hX).trans (mul_fin ZN XN)))
  rw [square_complex,htr]
  unfold ZN XN
  rw [ht]
  unfold nativeMixedPair resolventTracePair
  change (Complex.normSq (P.a i):ℂ)*(Complex.normSq ((L*R*(P.Y i*R)).trace):ℂ) =
    (Complex.normSq (P.a i):ℂ)*(Complex.normSq ((R*L*(R*P.Y i)).trace):ℂ)
  have htrace : (L*R*(P.Y i*R)).trace = (R*L*(R*P.Y i)).trace := by
    calc
      _ = ((L*R*P.Y i)*R).trace := by simp only [Matrix.mul_assoc]
      _ = (R*(L*R*P.Y i)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htrace]

theorem native_mixed_sum (P : NormalizedPencil n) (hd : 6≤n) :
    let H := P.balanced hd
    H.mixed (P.turnNative hd) =
      ∑ i : Fin P.m, Complex.normSq (P.a i.succ)*P.nativePairScore hd i.succ := by
  let H := P.balanced hd
  let c := fun (i : Fin P.m) (t : ℝ) => Complex.normSq (P.nativeMixedPair hd i.succ t)
  let w := fun i : Fin P.m => Complex.normSq (P.a i.succ)
  have he (t : ℝ) : mixedRow (tailPencil P.m) (H.X t) (P.turnNative hd t) =
       ∑ i : Fin P.m, (w i:ℂ)*(c i t:ℂ) := by
    unfold tailPencil mixedRow
    rw [total_list_complex,List.map_map,← total_list_complex,total_fin_C]
    exact Finset.sum_congr rfl (fun i _=>P.native_coupled hd i.succ t)
  have havg (i : Fin P.m) :
      ordinaryAverage.eval (fun t=> ((w i:ℂ)*(c i t:ℂ))) =
        (w i:ℂ)*(avgReal (c i):ℂ) := by
    rw [ordinaryAverage.scale,ordinary_average_real (P.nativeMixedPair_sq_continuous hd i.succ)]
  unfold BalancedInput.mixed mean
  change (1/(n:ℝ))^2*(ordinaryAverage.eval (fun t =>
    mixedRow (tailPencil P.m) (H.X t) (P.turnNative hd t))).re=_
  simp only [he,average_fin_add,havg,re_fin_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold nativePairScore w c
  ring

theorem native_tail_weight (P : NormalizedPencil n) (hd : 6≤n) :
    (∑ i : Fin P.m, Complex.normSq (P.a i.succ)) = (P.balanced hd).β := by
  have hs := P.weight_one
  have hmap (L : List (Fin P.m)) (f : Fin (P.m+1)→ℝ) :
      PPT.Analytic.total (L.map Fin.succ) f=PPT.Analytic.total L (fun i=>f i.succ) := by
    induction L with
    | nil => rfl
    | cons j L ih => simp only [List.map_cons,PPT.Analytic.total_cons,ih]
  rw [List.finRange_succ,PPT.Analytic.total_cons,hmap,total_fin_R] at hs
  have hw (j : Fin (P.m+1)) :
      PPT.Inertia.weight complexCoordinates.toReadout P.a j = Complex.normSq (P.a j) := by
    unfold PPT.Inertia.weight
    change (PPT.Trace.sq (P.a j)).re = _
    rw [square_complex,Complex.ofReal_re]
  simp only [hw] at hs
  change _ = 1-PPT.Inertia.weight complexCoordinates.toReadout P.a 0
  rw [hw]
  exact eq_sub_of_add_eq' hs

theorem native_mixed_from_pairs (P : NormalizedPencil n) (hd : 6≤n) {C : ℝ}
    (h : ∀ i : Fin P.m, P.nativePairScore hd i.succ ≤ C) :
    let H := P.balanced hd; H.mixed (P.turnNative hd) ≤ H.β*C := by
  change (P.balanced hd).mixed (P.turnNative hd) ≤ _
  rw [native_mixed_sum]
  calc
    _ ≤ ∑ i : Fin P.m, Complex.normSq (P.a i.succ)*C :=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h i) (Complex.normSq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul,native_tail_weight]

theorem finite_from_mixed_pairs (P : NormalizedPencil n) (hd : 6≤n) (hd' : n≤31)
    (h : ∀ i : Fin P.m, P.nativePairScore hd i.succ ≤ P.nativeMixedPrice hd) : False :=
  normalized_finite_exclusion P hd hd' (P.native_finite_determinant hd (P.native_mixed_from_pairs hd h))


end NormalizedPencil
end
end PPT.Concrete

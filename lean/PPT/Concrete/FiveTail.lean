import PPT.Concrete.FiveDeterminant

namespace PPT.Concrete.FiveParameters
open scoped BigOperators ComplexConjugate
open Matrix PPT.Inertia
noncomputable section
set_option maxHeartbeats 600000
variable {P : NormalizedPencil 5} (S : FiveParameters P)

private theorem coupling_native_cycle {n : ℕ} (R U V : CMat n) :
    coupling (U*R) (V*R) = (Complex.normSq (resolventTracePair R U V):ℂ) := by
  have ht : ((U*R)*(V*R)).trace=((R*U)*(R*V)).trace := by
    calc
      _ = ((U*R*V)*R).trace := by simp only [Matrix.mul_assoc]
      _ = (R*(U*R*V)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  change PPT.Trace.sq (PPT.Trace.tr (PPT.Frame.fin n) (PPT.Trace.mul (PPT.Frame.fin n) (U*R) (V*R))) = _
  rw [mul_fin (U*R) (V*R),tr_fin ((U*R)*(V*R)),square_complex,ht]
  rfl

private theorem unweighted_native (t : ℝ) (i : Fin (P.m+1)) :
    S.balanced.unweighted t i = P.Y i*S.resolvent t := by
  change PPT.Trace.mul (PPT.Frame.fin 5) (P.Y i) (S.resolvent t) = _
  exact mul_fin _ _

private theorem numeric_tail5 {a b c : ℝ}
    (hab : 100*a≤739*5^2*b) (hbc : b≤c) : 100*((1/5)^2*a)≤739*c := by
  linarith


private theorem angular_tail5 {g F : ℝ → ℝ} (hg : Continuous g) (hf : Continuous F)
    (h : ∀ t, 100*g t ≤ (739:ℝ)*5^2*(F t)^2) :
    100*avgReal g≤(739:ℝ)*5^2*avgReal (fun t => (F t)^2) := calc
  _ = _ := (avgReal_scale 100 g).symm
  _ ≤ _ := avgReal_mono (f:=fun t => 100*g t) (g:=fun t => (739:ℝ)*5^2*(F t)^2)
    (continuous_const.mul hg) (continuous_const.mul (hf.pow 2)) h
  _ = _ := avgReal_scale ((739:ℝ)*5^2) (fun t => (F t)^2)

theorem ordinary_tail_pair (i j : Fin (P.m+1))
    (hi : i ∈ tailPencil P.m) (hj : j ∈ tailPencil P.m) :
    100*S.balanced.tailPair i j ≤ 739*(rootMoment S.balanced.α)^2 := by
  let T := S.circleContext
  let H := S.balanced
  let F := P.inverseCircleTilt
  let R := S.resolvent
  let g := fun t => Complex.normSq (resolventTracePair (R t) (P.Y i) (P.Y j))
  have hg : Continuous g := by
    unfold g resolventTracePair
    apply Complex.continuous_normSq.comp
    exact ((T.continuousR.mul continuous_const).mul (T.continuousR.mul continuous_const)).matrix_trace
  have he (t : ℝ) : coupling (H.unweighted t i) (H.unweighted t j)=(g t:ℂ) := by
    change coupling (S.balanced.unweighted t i) (S.balanced.unweighted t j)=_
    rw [unweighted_native,unweighted_native]
    exact coupling_native_cycle (R t) (P.Y i) (P.Y j)
  have Htail : H.tailPair i j=(1/5:ℝ)^2*avgReal g := by
    change (1/5:ℝ)^2*(ordinaryAverage.eval (fun t =>
      coupling (H.unweighted t i) (H.unweighted t j))).re=_
    rw [funext he,ordinary_average_real (f:=g) hg,Complex.ofReal_re]
  have hb (t : ℝ) : 100*g t ≤ (739:ℝ)*5^2*(F t)^2 := by
    have h := circle_tail_pair P.Y P.disk (show 0<5 by decide) t (R t) (T.right_inv t)
      (circle_det_nonzero (P.Y 0) P.z P.leading_charpoly S.re_ne_zero t)
      i j (NormalizedPencil.tailPencil_ne_zero hi) (NormalizedPencil.tailPencil_ne_zero hj)
    change ‖resolventTracePair (R t) (P.Y i) (P.Y j)‖ ≤ Real.exp 1*5*F t at h
    change 100*Complex.normSq (resolventTracePair (R t) (P.Y i) (P.Y j)) ≤ _
    rw [← Complex.sq_norm]
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (show (0:ℝ)≤100 by norm_num)
    calc
      _ ≤ 100*(Real.exp 1*5*F t)^2 := H
      _ = (100*Real.exp 1^2)*(5^2*(F t)^2) := by ring
      _ ≤ _ := by
        have hE := mul_le_mul_of_nonneg_right (show 100*Real.exp 1^2≤739 by linarith [e_squared])
          (mul_nonneg (sq_nonneg (5:ℝ)) (sq_nonneg (F t)))
        convert hE using 1; ring

  have hh := angular_tail5 hg T.inverseCircleTilt_continuous hb
  have hk : avgReal (fun t => (F t)^2) ≤ (rootMoment H.α)^2 := T.inverseCircleTilt_moments.2
  calc
    _ = 100*((1/5:ℝ)^2*avgReal g) := congrArg (fun x : ℝ => 100*x) Htail
    _ ≤ _ := numeric_tail5 hh hk

theorem ordinary_tail : S.balanced.TailBound :=
  S.balanced.tailBound_of_each (fun i hi j hj => S.ordinary_tail_pair i j hi hj)


end
end PPT.Concrete.FiveParameters


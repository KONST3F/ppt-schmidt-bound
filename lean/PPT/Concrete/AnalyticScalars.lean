import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import PPT.Concrete.Scalars
import PPT.Analytic.DefectMoments

/-! Ordinary real analytic instances for the determinant comparison. -/

namespace PPT.Concrete
open scoped Topology BigOperators
open Filter
open PPT.Analytic.DefectConcentration
noncomputable section

def orderedRealLimit : OrderedLimit ℝ where
  tends s a := Tendsto s atTop (𝓝 a)
  constant _ := tendsto_const_nhds
  add hs ht := hs.add ht
  scale _c _ _ hs := tendsto_const_nhds.mul hs
  le hs ht h := le_of_tendsto_of_tendsto hs ht (Eventually.of_forall h)

def ordinaryExpLog : ExpLog ℝ where
  exp := Real.exp
  log := Real.log
  zero := Real.exp_zero
  add := Real.exp_add
  exp_log := fun _ h => Real.exp_log h
  exp_mono := fun _ _ h => Real.exp_le_exp.mpr h
  convex := by
    intro a x y ha hA
    simpa only [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha
        (show 0 ≤ 1-a by linarith) (show a+(1-a)=1 by ring)

private theorem list_total_append (s t : List ℕ) (f : ℕ → ℝ) :
    PPT.Analytic.total (s++t) f = PPT.Analytic.total s f + PPT.Analytic.total t f := by
  induction s with
  | nil => simp only [List.nil_append,PPT.Analytic.total_nil,zero_add]
  | cons i s ih =>
    rw [List.cons_append,PPT.Analytic.total_cons,PPT.Analytic.total_cons,ih,add_assoc]

private theorem list_total_range (N : ℕ) (f : ℕ → ℝ) :
    PPT.Analytic.total (List.range N) f = ∑ n ∈ Finset.range N, f n := by
  induction N with
  | zero => simp [PPT.Analytic.total]
  | succ N ih =>
    rw [List.range_succ,list_total_append,PPT.Analytic.total_cons,PPT.Analytic.total_nil,add_zero,ih,
       Finset.sum_range_succ]

theorem ordinary_log_series : LogSeries orderedRealLimit ordinaryExpLog.log := by
  intro z ha hb
  let f := fun n : ℕ => z^(n+1)/((n:ℝ)+1)
  have hz : |z| < 1 := abs_lt.mpr ⟨ha,hb⟩
  have H : HasSum f (-Real.log (1-z)) := Real.hasSum_pow_div_log_of_abs_lt_one hz
  have J := (hasSum_nat_add_iff' (f:=f) 1).2 H
  have S := J.tendsto_sum_nat
  change Tendsto (fun N => logTail N z) atTop (𝓝 (-Real.log (1-z)-z))
  rw [show (fun N => logTail N z) = fun N => ∑ n ∈ Finset.range N, f (n+1) by
    funext N
    unfold logTail
    rw [list_total_range]
    apply Finset.sum_congr rfl
    intro n hn
    simp [f,Nat.cast_succ,add_assoc,one_add_one_eq_two]]
  simpa [f] using S

theorem exp_geometric (h : ℝ) (hh : 0 ≤ h) (hh1 : h < 1) :
    Real.exp h*(1-h) ≤ 1 :=
  (le_div_iff₀ (by linarith : 0 < 1-h)).mp
    (Real.exp_bound_div_one_sub_of_interval hh hh1)

theorem e_squared : Real.exp 1 ^ 2 < 739/100 := by
  have he := Real.exp_bound' (x:=(1:ℝ)) (by norm_num) (by norm_num) (n:=10) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he 2) (by norm_num)

/-- Exp(2r) is bounded by the secant constant needed by the mixed estimate
through r=.3, not only for the large-dimension subinterval. -/
theorem mixed_exp_bound (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 3/10) :
    Real.exp (2*r) ≤ 1+14/5*r := by
  have hnum := Real.exp_bound' (x:=(3/5:ℝ)) (by norm_num) (by norm_num) (n:=10) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hnum
  have he : Real.exp (3/5) ≤ 1+14/5*(3/10:ℝ) := by linarith
  let a := (10:ℝ)/3*r
  have h0 : 0 ≤ a := by dsimp [a]; positivity
  have h1 : a ≤ 1 := by dsimp [a]; linarith
  have h := ordinaryExpLog.convex a (3/5) 0 h0 h1
  change Real.exp (a*(3/5)+(1-a)*0) ≤ a*Real.exp (3/5)+(1-a)*Real.exp 0 at h
  rw [Real.exp_zero,show a*(3/5)+(1-a)*0=2*r by dsimp [a]; ring] at h
  have H := mul_le_mul_of_nonneg_left he h0
  dsimp [a] at H h
  linarith

end
end PPT.Concrete


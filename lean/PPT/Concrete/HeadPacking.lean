import PPT.Concrete.HeadFilter
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Two-sign packing of the leading mode norms

The all-small case uses the cardinality bound and Cauchy--Schwarz.
Otherwise exactly one expensive summand is left in its side and the rest
is absorbed by a single sharp shoulder estimate.
-/

namespace PPT.Concrete
open PPT.Finite PPT.Analytic
open scoped BigOperators
noncomputable section

theorem real_smaller (x y : ℝ) : smaller x y = min x y := by
  unfold smaller
  split <;> (first | exact (min_eq_left (by linarith)).symm | exact (min_eq_right (by linarith)).symm)

theorem real_larger (x y : ℝ) : larger x y = max x y := by
  unfold larger
  split <;> (first | exact (max_eq_left (by linarith)).symm | exact (max_eq_right (by linarith)).symm)

theorem mode_cauchy {I : Type*} (S : Finset I) (b : I → ℝ) :
    (∑ i ∈ S, b i)^2 ≤ (S.card:ℝ)*(∑ i ∈ S, (b i)^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _=> (1:ℝ)) b

theorem shoulder_fold {p x B C : ℝ} (hp : 1<p) (hx : 0≤x)
    (hB : 0≤B) (hC : 0≤C) (hBC : B+C≤(p-1)*x^2) :
    (x+Real.sqrt ((p-1)*B))^2+p*C
      ≤(x+Real.sqrt ((p-1)*(B+C)))^2 := by
  let u := Real.sqrt ((p-1)*B)
  let v := Real.sqrt ((p-1)*(B+C))
  have hP : 0≤p-1 := by linarith
  have hh : u≤v := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hP)
  have hu := Real.sq_sqrt (show 0≤(p-1)*B by positivity)
  have hv := Real.sq_sqrt (show 0≤(p-1)*(B+C) by positivity)
  have hMax : v≤x*(p-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    change (Real.sqrt ((p-1)*(B+C)))^2 ≤ _
    rw [hv]
    have h := mul_le_mul_of_nonneg_left hBC hP
    nlinarith only [h]
  have hpair := mul_le_mul_of_nonneg_left (show u+v≤2*x*(p-1) by linarith)
    (sub_nonneg.mpr hh)
  have hg : (v-u)*(u+v)=(p-1)*C := by
    change u^2=(p-1)*B at hu
    change v^2=(p-1)*(B+C) at hv
    nlinarith only [hu,hv]
  rw [hg] at hpair
  have hdiff : C≤2*x*(v-u) := by
    apply (mul_le_mul_iff_right₀ (show 0<p-1 by linarith)).mp
    nlinarith only [hpair]
  change (x+u)^2+p*C≤(x+v)^2
  nlinarith only [hdiff,hg]

theorem sumsq_le_root {a b : ℝ} (_ha : 0≤a) (hb : 0≤b) (h : a^2≤b) :
    a≤Real.sqrt b := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  simpa only [Real.sq_sqrt hb] using h

def rawTotal (p δ : ℝ) :=
  let d := min δ (2/3)
  let V := vertex δ (moment (1-δ) (Real.sqrt (1-δ)))
  let B := 2*p*δ/((1-d/2)*Real.sqrt (1-d/2))
  if 2/3<δ then max B ((Real.sqrt V+Real.sqrt (shoulder p δ))^2) else B

theorem rawTotal_eq {D p δ : ℝ} (hD : 0<D) :
    rawTotal p δ = D^2*rawHead D p δ (moment (1-δ) (Real.sqrt (1-δ))) := by
  have h1 : D^2*firstHead D p δ = 2*p*δ/((1-min δ (2/3)/2)*Real.sqrt (1-min δ (2/3)/2)) := by
    unfold firstHead
    rw [real_smaller]
    change D^2 * (2*p*δ/(D*D*(1-min δ (2/3)/2)*Real.sqrt (1-min δ (2/3)/2)))=_
    rw [show D*D*(1-min δ (2/3)/2)*Real.sqrt (1-min δ (2/3)/2) =
      D^2*((1-min δ (2/3)/2)*Real.sqrt (1-min δ (2/3)/2)) by ring,
      div_mul_eq_div_div_swap, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hD.ne')]
  unfold rawTotal rawHead
  by_cases hh : 2/3<δ
  · rw [ite_eq_left hh,ite_eq_left hh,real_larger, mul_max_of_nonneg _ _ (by positivity),h1]
    simp only [show ∀ x : ℝ, PPT.Finite.Roots.root x=Real.sqrt x from fun _=>rfl]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hD.ne')]
  · rw [ite_eq_right hh,ite_eq_right hh,h1]

theorem mode_pack_small {I : Type*} {S T : Finset I} {l h t b : I → ℝ} {p : ℕ} {δ : ℝ}
    (hS : S.card ≤ p) (hT : T.card ≤ p)
    (hm : ∀ i, Mode (l i) (h i) (t i) (b i))
    (hδ : (∑ i ∈ S, l i)+(∑ i ∈ T, l i)=δ)
    (hlδ : ∀ i, l i≤δ) (hsm : ∀ i, l i≤2/3) :
    (∑ i ∈ S, b i)^2 + (∑ i ∈ T, b i)^2 ≤ rawTotal (p:ℝ) δ := by
  let d := min δ (2/3)
  let k := 2/((1-d/2)*Real.sqrt (1-d/2))
  have hk : 0≤k := div_nonneg (by norm_num)
    (mul_nonneg (by linarith [min_le_right δ (2/3)]) (Real.sqrt_nonneg _))
  have hb (i : I) : (b i)^2≤k*l i := by
    have hh := mode_small_exact (hm i) (le_min (hlδ i) (hsm i)) (min_le_right δ (2/3))
    unfold k d
    rw [div_mul_eq_mul_div]
    exact hh 
  have hf (U : Finset I) (hu : U.card≤p) :
      (∑ i ∈ U, b i)^2≤(p:ℝ)*(k*(∑ i ∈ U, l i)) := by
    have hh₁ := Finset.sum_le_sum (s := U) (fun i _ => hb i)
    rw [← Finset.mul_sum] at hh₁
    exact (mode_cauchy U b).trans (mul_le_mul (by exact_mod_cast hu) hh₁
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have ht := add_le_add (hf S hS) (hf T hT)
  have ht' : (p:ℝ)*(k*(∑ i ∈ S, l i)) + (p:ℝ)*(k*(∑ i ∈ T, l i))
      = (p:ℝ)*k*δ := by rw [← hδ]; ring
  rw [ht'] at ht
  have hv : ((p:ℝ)*k*δ)=2*(p:ℝ)*δ/((1-d/2)*Real.sqrt (1-d/2)) := by unfold k; ring
  rw [hv] at ht
  unfold rawTotal
  split
  · exact ht.trans (le_max_left _ _)
  · exact ht

theorem vertex_large {δ : ℝ} (hδ : 2/3<δ) (h1 : δ<1) :
    2*δ≤vertex δ (moment (1-δ) (Real.sqrt (1-δ))) := by
  unfold vertex
  rw [real_larger]
  apply le_trans _ (le_max_right _ _)
  change 2*δ≤2*δ/((1-δ/2)*Real.sqrt (1-δ/2))
  have h0 : 0<1-δ/2 := by linarith
  have hR : Real.sqrt (1-δ/2)≤1 := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (show 1-δ/2≤1 by linarith))
  rw [le_div_iff₀ (by positivity)]
  have hprod := mul_le_mul (show 1-δ/2≤1 by linarith) hR (Real.sqrt_nonneg _) zero_le_one
  nlinarith [mul_le_mul_of_nonneg_left hprod (show 0≤2*δ by linarith)]

theorem mode_pack_exception {I : Type*} [DecidableEq I] {S T : Finset I} {l h t b : I → ℝ}
    {p : ℕ} {δ : ℝ} (hp : 2≤p) (hS : S.card ≤ p) (hT : T.card ≤ p)
    (_hdis : Disjoint S T)
    (hm : ∀ i, Mode (l i) (h i) (t i) (b i))
    (hδ : (∑ i ∈ S, l i)+(∑ i ∈ T, l i)=δ)
    (h1 : δ<1)
    {j : I} (hj : j∈S) (hbig : 2/3<l j) :
    (∑ i ∈ S, b i)^2 + (∑ i ∈ T, b i)^2 ≤ rawTotal (p:ℝ) δ := by
  let V := vertex δ (moment (1-δ) (Real.sqrt (1-δ)))
  let x := Real.sqrt V
  let B := ∑ i ∈ S.erase j, (b i)^2
  let C := ∑ i ∈ T, (b i)^2
  let L₁ := ∑ i ∈ S.erase j, l i
  let L₂ := ∑ i ∈ T, l i
  have hln (i : I) := (hm i).1
  have hbn (i : I) := (hm i).2.2.2.2.2.1
  have hL₁ : 0≤L₁ := Finset.sum_nonneg (fun _ _ => hln _)
  have hL₂ : 0≤L₂ := Finset.sum_nonneg (fun _ _ => hln _)
  have hsum : L₁+l j+L₂=δ := by
    unfold L₁ L₂
    rw [Finset.sum_erase_add _ _ hj,hδ]
  have hδ' : 2/3<δ := by linarith
  have hV := vertex_large hδ' h1
  have hX : x^2=V := Real.sq_sqrt (show 0≤V from (by linarith : 0≤2*δ).trans hV)
  have hb : b j≤x := sumsq_le_root (hbn j) ((by linarith : 0≤2*δ).trans hV)
      (mode_vertex_bound (hm j) (by linarith) h1)
  have hs₁ (i : I) (hi : i∈S.erase j) : 3*l i≤1 := by
    have hu : l i≤L₁ := Finset.single_le_sum (fun _ _=>hln _) hi
    linarith
  have hs₂ (i : I) (hi : i∈T) : 3*l i≤1 := by
    have hu : l i≤L₂ := Finset.single_le_sum (fun _ _=>hln _) hi
    linarith
  have hB : 0≤B := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hC : 0≤C := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hBC : B+C≤(92/25)*(δ-2/3) := by
    have hB' : 25*B≤92*L₁ := by
      unfold B L₁
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum (fun i hi=>mode_tiny (hm i) (hs₁ i hi))
    have hC' : 25*C≤92*L₂ := by
      unfold C L₂
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum (fun i hi=>mode_tiny (hm i) (hs₂ i hi))
    linarith
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hp1 : 0≤(p:ℝ)-1 := by linarith
  have hBC' : B+C≤((p:ℝ)-1)*x^2 := by
    calc
      _ ≤ (92/25)*(δ-2/3) := hBC
      _ ≤ 2*δ := by linarith
      _ ≤ x^2 := hV.trans hX.symm.le
      _ ≤ _ := by nlinarith [mul_nonneg (show 0≤(p:ℝ)-2 by linarith) (sq_nonneg x)]
  have hS' : ((S.erase j).card:ℝ)≤(p:ℝ)-1 := by
    have hu : (S.erase j).card+1 = S.card := Finset.card_erase_add_one hj
    have ht : ((S.erase j).card:ℝ)+1 = (S.card:ℝ) := by exact_mod_cast hu
    have hh : (S.card:ℝ)≤p := by exact_mod_cast hS
    linarith
  have hSsq : (∑ i ∈ S.erase j, b i)^2≤((p:ℝ)-1)*B :=
    (mode_cauchy _ _).trans (mul_le_mul_of_nonneg_right hS' hB)
  have hSroot : (∑ i ∈ S.erase j, b i)≤Real.sqrt (((p:ℝ)-1)*B) :=
    sumsq_le_root (Finset.sum_nonneg (fun _ _ => hbn _)) (by positivity) hSsq
  have hSS : (∑ i ∈ S, b i)^2 ≤ (x+Real.sqrt (((p:ℝ)-1)*B))^2 := by
    apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=> hbn _)) _ 2
    rw [← Finset.sum_erase_add S b hj]
    linarith
  have hTsq : (∑ i ∈ T, b i)^2 ≤ (p:ℝ)*C :=
    (mode_cauchy T b).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hC)
  have hF := shoulder_fold (show (1:ℝ)<p by linarith) (Real.sqrt_nonneg V) hB hC hBC'
  have hg : ((p:ℝ)-1)*(B+C) ≤ shoulder (p:ℝ) δ := by
    have hh := mul_le_mul_of_nonneg_left hBC hp1
    unfold shoulder
    linarith only [hh]
  have hFF : (x+Real.sqrt (((p:ℝ)-1)*(B+C)))^2 ≤
      (x+Real.sqrt (shoulder (p:ℝ) δ))^2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg V) (Real.sqrt_nonneg _))
      (add_le_add_right (Real.sqrt_le_sqrt hg) x) 2
  unfold rawTotal
  rw [ite_eq_left hδ']
  exact ((add_le_add hSS hTsq).trans (hF.trans hFF)).trans (le_max_right _ _)

theorem mode_pack {I : Type*} [DecidableEq I] {S T : Finset I} {l h t b : I → ℝ} {p : ℕ} {δ : ℝ}
    (hp : 2≤p) (hS : S.card ≤ p) (hT : T.card ≤ p) (hdis : Disjoint S T)
    (hm : ∀ i, Mode (l i) (h i) (t i) (b i))
    (hδ : (∑ i ∈ S, l i)+(∑ i ∈ T, l i)=δ)
    (hlδ : ∀ i, l i≤δ) (h1 : δ<1)
    (hcover : ∀ i, i∈S ∨ i∈T) :
    (∑ i ∈ S, b i)^2 + (∑ i ∈ T, b i)^2 ≤ rawTotal (p:ℝ) δ := by
  by_cases hsm : ∀ i, l i≤2/3
  · exact mode_pack_small hS hT hm hδ hlδ hsm
  · push Not at hsm
    obtain ⟨j,hj⟩ := hsm
    obtain hs | ht := hcover j
    · exact mode_pack_exception hp hS hT hdis hm hδ h1 hs hj
    · rw [add_comm]
      exact mode_pack_exception hp hT hS hdis.symm hm (by rw [add_comm]; exact hδ) h1 ht hj

end
end PPT.Concrete

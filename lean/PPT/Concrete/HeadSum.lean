import PPT.Concrete.HeadBands
import PPT.Concrete.ComplexFinite

/-!
# Summing signed leading modes

The cardinalities of the two signs are bounded by (n+v)/2. Each finite
band has a common damping factor, and the band sum is bounded by the
trace-defect budget independently of the cutoff.
-/

namespace PPT.Concrete
open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Bridge.ResolventCount PPT.Singular PPT.Analytic TestMean
open scoped BigOperators ComplexConjugate

noncomputable section

def signSet {n : Nat} (e : Fin n→Bool) (q : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i=> e i = q)

theorem sideSet_disjoint {n : Nat} (e : Fin n→Bool) :
    Disjoint (signSet e false) (signSet e true) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [signSet,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
  rw [hi] at hj
  cases hj

theorem sideSet_cover {n : Nat} (e : Fin n→Bool) (i : Fin n) :
    i∈signSet e false ∨ i∈signSet e true := by
  simp only [signSet,Finset.mem_filter,Finset.mem_univ,true_and]
  cases e i <;> simp

theorem sideSet_union {n : Nat} (e : Fin n→Bool) :
    signSet e false ∪ signSet e true = Finset.univ := by
  ext i
  simp only [Finset.mem_union,Finset.mem_univ,iff_true]
  exact sideSet_cover e i

theorem signSet_true {n : Nat} (e : Fin n→Bool) :
    (signSet e true).card = plusCount e := by
  unfold signSet plusCount
  rw [← List.toFinset_finRange,← List.toFinset_filter]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)

theorem signSet_false {n : Nat} (e : Fin n→Bool) :
    (signSet e false).card = minusCount e := by
  unfold signSet minusCount
  have hp : (Finset.univ.filter (fun i=>e i=false) : Finset (Fin n)) =
      Finset.univ.filter (fun i=> !(e i) = true) := by
    ext i
    simp
  rw [hp,← List.toFinset_finRange,← List.toFinset_filter]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)

theorem signSet_bound {n v : Nat} (e : Fin n→Bool)
    (h : ((plusCount e:ℝ)-(minusCount e:ℝ))^2 = (v:ℝ)^2) (q : Bool) :
    (signSet e q).card ≤ count n v := by
  have he := (same_pair_count e).1
  have hzero : (((plusCount e:ℝ)-(minusCount e:ℝ))-(v:ℝ))*
      (((plusCount e:ℝ)-(minusCount e:ℝ))+(v:ℝ))=0 := by
    nlinarith only [h]
  obtain hx | hx := mul_eq_zero.mp hzero
  · have hh : (plusCount e:ℝ) = (minusCount e:ℝ)+(v:ℝ) := by linarith
    have hh' : plusCount e = minusCount e + v := by exact_mod_cast hh
    cases q <;> simp only [signSet_false,signSet_true,count] <;> omega
  · have hh : (minusCount e:ℝ) = (plusCount e:ℝ)+(v:ℝ) := by linarith
    have hh' : minusCount e = plusCount e + v := by exact_mod_cast hh
    cases q <;> simp only [signSet_false,signSet_true,count] <;> omega

variable {Θ : Type} {E : Average Θ ℂ} {n : Nat} (A : Angles E)
variable {e : Fin n→Bool} {z : Fin n→ℂ} (hz : ∀ i, Angles.Side complexCoordinates (e i) (z i))

def chooseFirst (q : Bool) (i : Fin n) : Stream A q :=
  if hi : e i=q then headFirst A complexCoordinates realArch (hi ▸ hz i) else emptyStream A q

def chooseSecond (q : Bool) (i : Fin n) : Stream A q :=
  if hi : e i=q then headSecond A complexCoordinates realArch (hi ▸ hz i) else emptyStream A q

def firstSum (q : Bool) : Stream A q := sumStream (signSet e q).toList (chooseFirst A hz q)
def secondSum (q : Bool) : Stream A q := sumStream (signSet e q).toList (chooseSecond A hz q)

theorem chooseRelated (q : Bool) (i : Fin n) : headRelated (chooseFirst A hz q i) (chooseSecond A hz q i) := by
  unfold chooseFirst chooseSecond
  split
  · exact head_exact_relation A complexCoordinates realArch _
  · intro j
    simp [emptyStream]

theorem sumsRelated (q : Bool) : headRelated (firstSum A hz q) (secondSum A hz q) := by
  intro j
  unfold firstSum secondSum
  rw [sumStream_coeff,sumStream_coeff,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>chooseRelated A hz q i j)

theorem sumSecondDecay (q : Bool) : Decays complexCoordinates.toReadout E (secondSum A hz q).rem := by
  unfold secondSum
  apply sum_decay
  intro i
  unfold chooseSecond
  split
  · exact head_second_decay A complexCoordinates realArch _
  · exact empty_decay complexCoordinates.toReadout A q

theorem both_sum_signal {f : Bool→Fin n→ℂ} {g : Fin n→ℂ}
    (h : ∀ q i, e i=q → f q i = g i) :
    (∑ i ∈ signSet e false, f false i)+(∑ i ∈ signSet e true, f true i)=∑ i, g i := by
  have hf (q : Bool) : (∑ i ∈ signSet e q, f q i)=(∑ i ∈ signSet e q, g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact h q i (Finset.mem_filter.mp hi).2
  rw [hf,hf,← Finset.sum_union (sideSet_disjoint e),sideSet_union]

theorem firstSignal (t : Θ) :
    bothEven A (firstSum A hz) 0 t = ∑ i, (A.rot (z i) t-eps (e i)) := by
  unfold bothEven evenRemainder firstSum
  simp only [pow_zero,one_mul,sumStream_rem,Finset.mul_sum]
  apply both_sum_signal (e := e) (f := fun q i=>A.u q t*(chooseFirst A hz q i).rem 0 t)
  intro q i hi
  unfold chooseFirst
  rw [dite_eq_left hi]
  have h := head_first_point A complexCoordinates realArch (hi ▸ hz i) t
  simpa only [eps,hi] using h

theorem secondSignal (t : Θ) :
    bothEven A (secondSum A hz) 0 t = ∑ i, A.centered (z i) t := by
  unfold bothEven evenRemainder secondSum
  simp only [pow_zero,one_mul,sumStream_rem,Finset.mul_sum]
  apply both_sum_signal (e := e) (f := fun q i=>A.u q t*(chooseSecond A hz q i).rem 0 t)
  intro q i hi
  unfold chooseSecond
  rw [dite_eq_left hi]
  exact head_second_point A complexCoordinates realArch (hi ▸ hz i) t

theorem boundedHeadSum {a δ : ℝ} (ha : 0≤a) (ha' : a≤4) (hd1 : δ<1)
    (huz : ∀ i, Complex.normSq (z i)≤1)
    (hδ : (∑ i : Fin n, (1-(magnitude (z i).re)^2+(z i).im^2))=δ)
    {p : ℕ} (hp : 2≤p) (hp' : ∀ q, (signSet e q).card≤p) :
    bothEnergy A complexCoordinates.toReadout (firstSum A hz) (secondSum A hz) a 0
      ≤ rawTotal (p:ℝ) δ * damping a (harmonic (1-δ)) := by
  let l (i : Fin n) := 1-(magnitude (z i).re)^2+(z i).im^2
  let h (i : Fin n) := 1-Complex.normSq (z i)
  let t (i : Fin n) := magnitude (z i).re
  let b (i : Fin n) := rms complexCoordinates.toReadout E (A.centered (z i))
  have hm (i) : Mode (l i) (h i) (t i) (b i) := by
    have hu : complexCoordinates.re (PPT.Trace.sq (z i))=Complex.normSq (z i) := by
      change (PPT.Trace.sq (z i)).re=_
      rw [square_complex,Complex.ofReal_re]
    have hmode := A.mode_data complexCoordinates realArch (hz i) (hu.symm ▸ huz i)
    rw [hu] at hmode
    exact hmode
  have hn : 0≤δ := hδ ▸ Finset.sum_nonneg (fun i _=>(hm i).1)
  have hl (i) : l i≤δ := by
    rw [← hδ]
    exact Finset.single_le_sum (f:=l) (fun i _=>(hm i).1) (Finset.mem_univ i)
  have hδ' : (∑ i ∈ signSet e false, l i)+(∑ i ∈ signSet e true, l i) = δ := by
    rw [← Finset.sum_union (sideSet_disjoint e),sideSet_union]
    exact hδ
  let w := damping a (harmonic (1-δ))
  have hw : 0≤w := by
    have ho : 0≤harmonic (1-δ) := by
      unfold harmonic
      rw [real_larger]
      exact (sq_nonneg _).trans (le_max_left _ _)
    exact (damping_mono (same ha) ha' (same ho) (harmonic_unit hn hd1)).nn
  have hmodes := mode_pack hp (hp' false) (hp' true) (sideSet_disjoint e) hm hδ' hl hd1 (sideSet_cover e)
  apply both_head_le A complexCoordinates.toReadout _ _ realArch (sumsRelated A hz) ha (sumSecondDecay A hz)
  intro N
  have hband (q : Bool) :
      headPartial complexCoordinates.toReadout (firstSum A hz q) a N ≤
        w*(∑ i ∈ signSet e q, b i)^2 := by
    apply head_band_pack (signSet e q) (chooseFirst A hz q) ha' hw b (fun i _=>(hm i).2.2.2.2.2.1)
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    unfold chooseFirst
    rw [dite_eq_left hi']
    exact single_head_partial A (hi' ▸ hz i) ha ha' hn hd1 (huz i) (hl i) N
  have ht := add_le_add (hband false) (hband true)
  have hs := mul_le_mul_of_nonneg_left hmodes hw
  change _ ≤ rawTotal (p:ℝ) δ * w
  linarith only [ht,hs]


end
end PPT.Concrete

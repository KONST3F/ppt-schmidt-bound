import PPT.Concrete.HeadPacking
import PPT.Concrete.BandPairing
import PPT.Finite.HeadEven
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Concrete leading finite bands

Apply a Euclidean triangle inequality to each finite band. Its weight is
nonnegative at every frequency; the available full energy bounds the
band of each individual mode by a decay argument.
-/

namespace PPT.Concrete
open PPT.Finite PPT.Finite.Phase PPT.Inertia PPT.Bridge.Harmonics
open PPT.Bridge.Exchange PPT.Singular PPT.Analytic TestMean
open scoped BigOperators ComplexConjugate

noncomputable section

theorem real_headWeight_nn {a : ℝ} (ha : a≤4) (j : Nat) :
    0≤headWeight a j := headWeight_nn ha j

def headVector {Θ : Type} {E : Average Θ ℂ} {A : Angles E} {e : Bool}
    (F : Stream A e) (a : ℝ) (N : Nat) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun (j : Fin N) => (Real.sqrt (headWeight a (j:Nat)):ℂ)* F.coeff j)

theorem read_norm_square (z : ℂ) : complexCoordinates.re (PPT.Trace.sq z) = ‖z‖^2 := by
  change (PPT.Trace.sq z).re = _
  rw [square_complex,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem headVector_norm {Θ : Type} {E : Average Θ ℂ} {A : Angles E} {e : Bool}
    (F : Stream A e) {a : ℝ} (ha : a≤4) (N : Nat) :
    ‖headVector F a N‖^2 = headPartial complexCoordinates.toReadout F a N := by
  unfold headPartial
  rw [EuclideanSpace.norm_sq_eq,total_range_R,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  unfold headVector
  rw [show (WithLp.toLp 2 (fun (j : Fin N) => (Real.sqrt (headWeight a (j:Nat)):ℂ)*F.coeff j) : 
    EuclideanSpace ℂ (Fin N)) j = (Real.sqrt (headWeight a (j:Nat)):ℂ)*F.coeff j by rfl]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (real_headWeight_nn ha j),read_norm_square]

theorem total_list_complex {I : Type} (s : List I) (f : I→ℂ) :
    PPT.total s f = (s.map f).sum := by
  induction s with
  | nil => rfl
  | cons i s ih => 
    change f i + PPT.total s f = f i + (s.map f).sum
    rw [ih]

theorem sumStream_coeff {Θ : Type} {E : Average Θ ℂ} {A : Angles E} {e : Bool} {I : Type}
    (S : Finset I) (F : I → Stream A e) (j : Nat) :
    (sumStream S.toList F).coeff j = ∑ i ∈ S, (F i).coeff j := by
  classical
  change PPT.total S.toList _ = _
  rw [total_list_complex,← List.sum_toFinset _ S.nodup_toList,S.toList_toFinset]

theorem sumStream_rem {Θ : Type} {E : Average Θ ℂ} {A : Angles E} {e : Bool} {I : Type}
    (S : Finset I) (F : I → Stream A e) (j : Nat) (t : Θ) :
    (sumStream S.toList F).rem j t = ∑ i ∈ S, (F i).rem j t := by
  classical
  change PPT.total S.toList _ = _
  rw [total_list_complex,← List.sum_toFinset _ S.nodup_toList,S.toList_toFinset]

theorem headVector_sum {Θ : Type} {E : Average Θ ℂ} {A : Angles E} {e : Bool} {I : Type}
    (S : Finset I) (F : I → Stream A e) (a : ℝ) (N : Nat) :
    headVector (sumStream S.toList F) a N = ∑ i ∈ S, headVector (F i) a N := by
  ext j
  unfold headVector
  change (Real.sqrt (headWeight a (j:Nat)):ℂ) * (sumStream S.toList F).coeff j = _
  rw [sumStream_coeff,Finset.mul_sum]
  simp only [WithLp.ofLp_sum,Finset.sum_apply]

theorem head_band_pack {Θ : Type} {E : Average Θ ℂ} {A : Angles E} {e : Bool} {I : Type}
    (S : Finset I) (F : I → Stream A e) {a q : ℝ} (ha : a≤4) (hq : 0≤q)
    (b : I→ℝ) (hb : ∀ i∈S, 0≤b i) (N : Nat)
    (h : ∀ i∈S, headPartial complexCoordinates.toReadout (F i) a N ≤ q*(b i)^2) :
    headPartial complexCoordinates.toReadout (sumStream S.toList F) a N ≤
      q*(∑ i ∈ S, b i)^2 := by
  rw [← headVector_norm _ ha,headVector_sum]
  have hv (i : I) (hi : i∈S) : ‖headVector (F i) a N‖≤Real.sqrt q*(b i) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (hb i hi))
    rw [headVector_norm _ ha,mul_pow,Real.sq_sqrt hq]
    exact h i hi
  have hh := (norm_sum_le _ _).trans (Finset.sum_le_sum (s:=S) (fun i hi=> hv i hi))
  rw [← Finset.mul_sum] at hh
  have hs := pow_le_pow_left₀ (norm_nonneg (∑ i ∈ S, headVector (F i) a N)) hh 2
  rw [mul_pow,Real.sq_sqrt hq] at hs
  exact hs

theorem single_head_energy {Θ : Type} {E : Average Θ ℂ}
    (A : Angles E) {e : Bool} {z : ℂ} (hz : Angles.Side complexCoordinates e z) (a : ℝ) :
    let b := rms complexCoordinates.toReadout E (A.centered z)
    let v := Complex.normSq (cayley (eps e*z))
    headEnergy complexCoordinates.toReadout (headFirst A complexCoordinates realArch hz)
      (headSecond A complexCoordinates realArch hz) a 0 = damping a v*b^2 := by
  let v := Complex.normSq (cayley (eps e*z))
  unfold headEnergy
  have e1 : mass E ((headFirst A complexCoordinates realArch hz).rem 0) =
      mass E (fun t => A.rot z t-eps e) := by
    rw [← mass_unit (A.u e) _ (A.unit_u e),show
      (fun t=>A.u e t*(headFirst A complexCoordinates realArch hz).rem 0 t) =
       (fun t=>A.rot z t-eps e) from funext (head_first_point A complexCoordinates realArch hz)]
  have e2 : mass E ((headSecond A complexCoordinates realArch hz).rem 0) =
      mass E (A.centered z) := by
    rw [← mass_unit (A.u e) _ (A.unit_u e),show
      (fun t=>A.u e t*(headSecond A complexCoordinates realArch hz).rem 0 t) =
       A.centered z from funext (head_second_point A complexCoordinates realArch hz)]
  simp only [e1,e2,A.toTestMean.rms_sq _ (A.regular_centered complexCoordinates hz)]
  have h := scalar_band_ratio A hz
  change (1-v)^2 * (mass E (A.centered z)).re =
      4*(1+v)*(mass E (fun t => A.rot z t-eps e)).re at h
  change (mass E (A.centered z)).re - a*(mass E (fun t=>A.rot z t-eps e)).re =
    damping a v*(mass E (A.centered z)).re
  have h0 : 0≤v := Complex.normSq_nonneg _
  unfold damping
  field_simp [show 1+v≠0 by positivity]
  linear_combination a*h

theorem single_head_partial {Θ : Type} {E : Average Θ ℂ}
    (A : Angles E) {e : Bool} {z : ℂ} (hz : Angles.Side complexCoordinates e z)
    {a δ : ℝ} (ha : 0≤a) (ha' : a≤4) (hd0 : 0≤δ) (hd1 : δ<1)
    (huz : Complex.normSq z≤1) (hlz : 1-(magnitude z.re)^2+z.im^2≤δ) (N : Nat) :
    headPartial complexCoordinates.toReadout (headFirst A complexCoordinates realArch hz) a N ≤
      damping a (harmonic (1-δ))*(rms complexCoordinates.toReadout E (A.centered z))^2 := by
  have he : e = positiveSide z.re := by
    cases e
    · simpa [Angles.Side,complexCoordinates,positiveSide] using hz.le
    · simpa [Angles.Side,complexCoordinates,positiveSide] using hz
  have hq := phase_scalar he huz hlz hd1
  have hm := damping_mono (same ha) ha' (⟨Complex.normSq_nonneg _,hq⟩ :
    Bound (Complex.normSq (cayley (eps e*z))) (harmonic (1-δ))) (harmonic_unit hd0 hd1)
  have he₁ := head_partial_le_energy complexCoordinates.toReadout (headFirst A complexCoordinates realArch hz)
    (headSecond A complexCoordinates realArch hz) realArch (head_exact_relation A complexCoordinates realArch hz)
    ha ha' (head_first_decay A complexCoordinates realArch hz) N
  rw [single_head_energy A hz] at he₁
  exact he₁.trans (mul_le_mul_of_nonneg_right hm.le (sq_nonneg _))


end
end PPT.Concrete

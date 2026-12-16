import PPT.Concrete.SignedGeometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators
open Complex Metric Set
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section

def cplx (d : PPT.Finite.Phase.C ℝ) : ℂ := ⟨d.re,d.im⟩

theorem cplx_read (z : ℂ) : cplx (read complexCoordinates z)=z := by exact Complex.ext rfl rfl
theorem read_cplx (p : PPT.Finite.Phase.C ℝ) : read complexCoordinates (cplx p)=p := by
  cases p
  rfl

theorem total_range_R (N : Nat) (f : Nat → ℝ) :
    PPT.Analytic.total (List.range N) f = ∑ j ∈ Finset.range N, f j := by
  have ha (l r : List Nat) : PPT.Analytic.total (l++r) f =
      PPT.Analytic.total l f + PPT.Analytic.total r f := by
    induction l with
    | nil => simp only [List.nil_append,PPT.Analytic.total_nil,zero_add]
    | cons j l ih =>
      rw [List.cons_append,PPT.Analytic.total_cons,PPT.Analytic.total_cons,ih,add_assoc]
  induction N with
  | zero => simp [PPT.Analytic.total]
  | succ N ih => rw [List.range_succ,ha,ih,Finset.sum_range_succ]; simp [PPT.Analytic.total]

theorem total_fin_R {n : Nat} (f : Fin n → ℝ) :
    PPT.Analytic.total (List.finRange n) f = ∑ i, f i := by
  have hm {a b : Type} (l : List a) (u : a → b) (g : b → ℝ) :
      PPT.Analytic.total (l.map u) g = PPT.Analytic.total l (g ∘ u) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.map_cons,PPT.Analytic.total_cons,ih,Function.comp_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,PPT.Analytic.total_cons,hm,ih,Fin.sum_univ_succ]
    rfl

theorem total_fin_C {n : Nat} (f : Fin n → ℂ) :
    PPT.total (List.finRange n) f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,show PPT.total (0::(List.finRange n).map Fin.succ) f =
      f 0 + PPT.total ((List.finRange n).map Fin.succ) f from rfl,PPT.Trace.total_map,ih,Fin.sum_univ_succ]

theorem re_fin_sum {I : Type} (s : Finset I) (f : I → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum Complex.reLm _ _

def payoffBand (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ) (F : Bool → Nat → ℂ) : ℂ :=
  ∑ e, ∑ j ∈ Finset.range N, ((modeWeight ℝ j:ℝ):ℂ)*conj (cplx (d e j)) * F e j

theorem payoff_self (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ) :
    (payoffBand N d (fun e j => cplx (d e j))).re = combined N d := by
  unfold payoffBand combined band
  rw [Fintype.sum_bool,Complex.add_re,total_range_R,total_range_R,re_fin_sum,re_fin_sum,add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
      Complex.conj_im,cplx,PPT.Finite.Phase.norm,zero_mul,sub_zero] <;> ring

theorem payoff_rotate {n : Nat} (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ)
    (w : ℂ) (z : Fin n → ℂ) (p : Fin n → Nat → ℂ) :
    (conj w * payoffBand N d (fun e j => ∑ i, if e=positiveSide (z i).re then p i j else 0)).re =
      boundaryPair complexCoordinates N d z (fun i j => read complexCoordinates (conj w*p i j)) := by
  classical
  unfold payoffBand
  simp only [Finset.mul_sum, ← mul_assoc]
  let c (e : Bool) (j : Nat) (i : Fin n) :=
    conj w * ((modeWeight ℝ j:ℝ):ℂ) * conj (cplx (d e j)) *
       (if e=positiveSide (z i).re then p i j else 0)
  change (∑ e : Bool, ∑ j ∈ Finset.range N, ∑ i : Fin n, c e j i).re = _
  have hswap : (∑ e : Bool, ∑ j ∈ Finset.range N, ∑ i : Fin n, c e j i) =
      ∑ i : Fin n, ∑ j ∈ Finset.range N, ∑ e : Bool, c e j i := by
    calc
      _ = ∑ e : Bool, ∑ i : Fin n, ∑ j ∈ Finset.range N, c e j i := by
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ e : Bool, ∑ j ∈ Finset.range N, c e j i := Finset.sum_comm
      _ = _ := by exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap]
  unfold boundaryPair aligned
  rw [re_fin_sum,total_fin_R]
  apply Finset.sum_congr rfl
  intro i _
  rw [re_fin_sum,total_range_R]
  apply Finset.sum_congr rfl
  intro j _
  have hx : (∑ e : Bool,c e j i) =
      ((modeWeight ℝ j:ℝ):ℂ) * (conj (cplx (d (positiveSide (z i).re) j)) * (conj w*p i j)) := by
    rw [Fintype.sum_bool]
    dsimp only [c]
    cases positiveSide (z i).re <;> simp <;> ring
  rw [hx]
  let q := conj w*p i j
  change (((modeWeight ℝ j:ℝ):ℂ)* (conj (cplx (d (positiveSide (z i).re) j))*q)).re =
    modeWeight ℝ j*pair false (d (positiveSide (z i).re) j) (PPT.Finite.Phase.read complexCoordinates q)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,conj_re,conj_im,
       cplx,PPT.Finite.Phase.read,complexCoordinates,pair,Bool.false_eq_true,ite_false]
  ring

theorem payoff_deriv {F : Bool → Nat → ℂ → ℂ} {F' : Bool → Nat → ℂ} (N : Nat)
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ) {z : ℂ}
    (h : ∀ e j, HasDerivAt (F e j) (F' e j) z) :
    HasDerivAt (fun z => payoffBand N d (fun e j => F e j z)) (payoffBand N d F') z :=
  HasDerivAt.fun_sum fun e _ => HasDerivAt.fun_sum fun j _ =>
    (h e j).const_mul (((modeWeight ℝ j:ℝ):ℂ)*conj (cplx (d e j)))

theorem payoff_diffOn {F : Bool → Nat → ℂ → ℂ} (N : Nat)
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ) {S : Set ℂ}
    (h : ∀ e j, DifferentiableOn ℂ (F e j) S) :
    DifferentiableOn ℂ (fun z => payoffBand N d (fun e j => F e j z)) S := by
  unfold payoffBand
  exact DifferentiableOn.fun_sum fun e _ => DifferentiableOn.fun_sum fun j _ =>
    (h e j).const_mul _

end
end PPT.Concrete


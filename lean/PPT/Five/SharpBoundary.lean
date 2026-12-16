
import PPT.Five.ModeWeights
import PPT.Five.Chord
import PPT.Concrete.SignedBoundary

namespace PPT.Concrete
open scoped ComplexConjugate BigOperators Polynomial
open Complex Metric Set Polynomial
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section
local instance {p : Prop} : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 1500000
variable {n : Nat}

def boundaryPair5 (L : Coordinates ℂ ℝ) (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ)
    (z : Fin n → ℂ) (p : Fin n → Nat → PPT.Finite.Phase.C ℝ) :=
  PPT.Analytic.total (List.finRange n) (fun i =>
    PPT.Finite.Five.aligned N (d (positiveSide (L.re (z i)))) (p i))

def SharpComponents5 (L : Coordinates ℂ ℝ) (D B : PPT.Singular.Matrix n ℂ) (r : ℂ)
    (z : Fin n → ℂ) (p : Fin n → Nat → PPT.Finite.Phase.C ℝ) : Prop :=
  Components L D B r z p ∧
  ∀ i, PPT.Finite.Five.ChordSegment
    (Geometry.qnorm (magnitude (L.re (z i))) ((L.im (z i))^2))
    (primitiveChord5 (Geometry.qreal (magnitude (L.re (z i))) ((L.im (z i))^2))) (p i)

def SharpSupport5 (L : Coordinates ℂ ℝ) (D B : PPT.Singular.Matrix n ℂ)
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ) (c e Q ρ : ℝ) : Prop :=
  ∀ (N : Nat) (x y w : ℝ), ∃ (r : ℂ) (z : Fin n → ℂ) (p : Fin n → Nat → PPT.Finite.Phase.C ℝ),
    Geometry.onChart (L.re r) (L.im r) c e Q ρ ∧ SharpComponents5 L D B r z p ∧
    ρ*PPT.Finite.Five.combined N d ≤ Roots.root (ρ+Geometry.sqNorm (c/Q) (e/Q))*
      (boundaryPair5 L N d z p + x*(L.re (PPT.Trace.sq r)-ρ) +
       y*firstTest L D B r + w*secondTest L B r)

def payoffBand5 (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ) (F : Bool → Nat → ℂ) : ℂ :=
  ∑ e, ∑ j ∈ Finset.range N, ((PPT.Finite.Five.modeWeight ℝ j:ℝ):ℂ)*conj (cplx (d e j)) * F e j

theorem payoff_self5 (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ) :
    (payoffBand5 N d (fun e j => cplx (d e j))).re = PPT.Finite.Five.combined N d := by
  unfold payoffBand5 PPT.Finite.Five.combined PPT.Finite.Five.band
  rw [Fintype.sum_bool,Complex.add_re,total_range_R,total_range_R,re_fin_sum,re_fin_sum,add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
      Complex.conj_im,cplx,PPT.Finite.Phase.norm,zero_mul,sub_zero] <;> ring

theorem payoff_rotate5 {n : Nat} (N : Nat) (d : Bool → Nat → PPT.Finite.Phase.C ℝ)
    (w : ℂ) (z : Fin n → ℂ) (p : Fin n → Nat → ℂ) :
    (conj w * payoffBand5 N d (fun e j => ∑ i, if e=positiveSide (z i).re then p i j else 0)).re =
      boundaryPair5 complexCoordinates N d z (fun i j => read complexCoordinates (conj w*p i j)) := by
  classical
  unfold payoffBand5
  simp only [Finset.mul_sum, ← mul_assoc]
  let c (e : Bool) (j : Nat) (i : Fin n) :=
    conj w * ((PPT.Finite.Five.modeWeight ℝ j:ℝ):ℂ) * conj (cplx (d e j)) *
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
  unfold boundaryPair5 PPT.Finite.Five.aligned
  rw [re_fin_sum,total_fin_R]
  apply Finset.sum_congr rfl
  intro i _
  rw [re_fin_sum,total_range_R]
  apply Finset.sum_congr rfl
  intro j _
  have hx : (∑ e : Bool,c e j i) =
      ((PPT.Finite.Five.modeWeight ℝ j:ℝ):ℂ) * (conj (cplx (d (positiveSide (z i).re) j)) * (conj w*p i j)) := by
    rw [Fintype.sum_bool]
    dsimp only [c]
    cases positiveSide (z i).re <;> simp <;> ring
  rw [hx]
  let q := conj w*p i j
  change (((PPT.Finite.Five.modeWeight ℝ j:ℝ):ℂ)* (conj (cplx (d (positiveSide (z i).re) j))*q)).re =
    PPT.Finite.Five.modeWeight ℝ j*pair false (d (positiveSide (z i).re) j) (PPT.Finite.Phase.read complexCoordinates q)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,conj_re,conj_im,
       cplx,PPT.Finite.Phase.read,complexCoordinates,pair,Bool.false_eq_true,ite_false]
  ring

theorem payoff_deriv5 {F : Bool → Nat → ℂ → ℂ} {F' : Bool → Nat → ℂ} (N : Nat)
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ) {z : ℂ}
    (h : ∀ e j, HasDerivAt (F e j) (F' e j) z) :
    HasDerivAt (fun z => payoffBand5 N d (fun e j => F e j z)) (payoffBand5 N d F') z :=
  HasDerivAt.fun_sum fun e _ => HasDerivAt.fun_sum fun j _ =>
    (h e j).const_mul (((PPT.Finite.Five.modeWeight ℝ j:ℝ):ℂ)*conj (cplx (d e j)))

theorem payoff_diffOn5 {F : Bool → Nat → ℂ → ℂ} (N : Nat)
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ) {S : Set ℂ}
    (h : ∀ e j, DifferentiableOn ℂ (F e j) S) :
    DifferentiableOn ℂ (fun z => payoffBand5 N d (fun e j => F e j z)) S := by
  unfold payoffBand5
  exact DifferentiableOn.fun_sum fun e _ => DifferentiableOn.fun_sum fun j _ =>
    (h e j).const_mul _


theorem real_pairing_support5 (D B : PPT.Singular.Matrix n ℂ)
    (d : Bool → Nat → PPT.Finite.Phase.C ℝ) (c e Q ρ : ℝ) (hρ : 0<ρ)
    (z : ℂ → Fin n → ℂ) (P : Bool → Nat → ℂ → ℂ) (G : Bool → Nat → ℂ → ℂ)
    (hG : ∀ b j, DifferentiableOn ℂ (G b j) (chartSet c e Q ρ))
    (hD : ∀ b j, HasDerivAt (G b j) (cplx (d b j)) 0)
    (hV : ∀ b j r, r ∈ chartSet c e Q ρ →
      G b j r = ∑ i, if b=positiveSide (z r i).re then P b j (z r i) else 0)
    (hC : ∀ w : ℂ, ‖w‖=1 →
      let r := chartMap (chartCenter c e Q) ρ w
      SharpComponents5 complexCoordinates D B r (z r)
        (fun i j => PPT.Finite.Phase.read complexCoordinates (conj w*P (positiveSide (z r i).re) j (z r i)))) :
    SharpSupport5 complexCoordinates D B d c e Q ρ := by
  intro N x y v
  let o := chartCenter c e Q
  let φ := chartMap o ρ
  let F (w : ℂ) := payoffBand5 N d (fun b j => G b j (φ w)) + w*corrective D B o x y v (φ w)
  have hp0 : φ 0=0 := chartMap_zero o ρ
  have hp := chartMap_deriv o ρ
  have hpD := chartMap_diffOn o ρ hρ
  have hFD : DifferentiableOn ℂ F (closedBall 0 1) :=
    ((payoff_diffOn5 N d hG).comp hpD (chartMap_maps c e Q ρ hρ)).add
      (differentiableOn_id.mul ((corrective_diff D B o x y v).comp_differentiableOn hpD))
  have hd := (payoff_deriv5 N d hD).comp_of_eq 0 hp hp0.symm
  have hq := (corrective_diff D B o x y v 0).hasDerivAt.comp_of_eq 0 hp hp0.symm
  have hwq := (hasDerivAt_id' 0).mul hq
  have hF0 : HasDerivAt F
      (payoffBand5 N d (fun b j => cplx (d b j)) * ((ρ/chartRadius o ρ : ℝ):ℂ)) 0 := by
    convert hd.add hwq using 1
    · rfl
    · simp [Function.comp_apply,chartMap_zero,corrective_zero]
  obtain ⟨w,hw,hb⟩ := cauchy_support_unit hFD
  let r := φ w
  have hr : r ∈ chartSet c e Q ρ := chartMap_on c e Q ρ hρ w hw.le
  let p : Fin n → Nat → PPT.Finite.Phase.C ℝ :=
    fun i j=>PPT.Finite.Phase.read complexCoordinates
      (conj w*P (positiveSide (z r i).re) j (z r i))
  refine ⟨r,z r,p,hr,hC w hw,?_⟩
  have hw1 : conj w*w=1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one]
  have hb' : (conj w*F w).re = boundaryPair5 complexCoordinates N d (z r) p +
      x*(complexCoordinates.re (PPT.Trace.sq r)-ρ) +
      y*firstTest complexCoordinates D B r + v*secondTest complexCoordinates B r := by
    have hh : (fun b j => G b j (φ w)) =
        fun b j => ∑ i, if b=positiveSide (z r i).re then P (positiveSide (z r i).re) j (z r i) else 0 := by
      funext b j
      rw [hV b j r hr]
      exact Finset.sum_congr rfl fun i _=> by
        by_cases he : b=positiveSide (z r i).re <;> simp [he]
    change (conj w*(payoffBand5 N d (fun b j => G b j (φ w)) + w*corrective D B o x y v (φ w))).re = _
    rw [_root_.mul_add,← mul_assoc (conj w) w,hw1,one_mul,hh,Complex.add_re,
      payoff_rotate5 N d w (z r) (fun i j => P (positiveSide (z r i).re) j (z r i)),
      corrective_cancellation D B o ρ x y v hρ hw]
    simp only [← add_assoc, r, p, φ]
  have hleft : (deriv F 0).re = PPT.Finite.Five.combined N d * (ρ/chartRadius o ρ) := by
    rw [hF0.deriv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      payoff_self5]
  rw [hleft,hb'] at hb
  have hR : 0<chartRadius o ρ := rad_pos complexCoordinates o ρ hρ
  have hh := mul_le_mul_of_nonneg_right hb hR.le
  rw [← mul_div_assoc,div_mul_cancel₀ _ hR.ne'] at hh
  rw [← chartRadius_eq]
  exact (by simpa only [mul_comm] using hh)

#print axioms payoff_self5
#print axioms real_pairing_support5
end
end PPT.Concrete


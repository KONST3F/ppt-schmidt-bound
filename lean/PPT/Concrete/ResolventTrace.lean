import PPT.Concrete.Scalars
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators Polynomial Matrix.Norms.Operator
open Complex Metric Set Filter
open Polynomial

noncomputable section

abbrev CMat (n : Nat) := _root_.Matrix (Fin n) (Fin n) ℂ

variable {n : Nat}

def resolventArg (D B : CMat n) (r w : ℂ) : CMat n := w • 1 - (D+r • B)
def resolvent (D B : CMat n) (r w : ℂ) : CMat n := (resolventArg D B r w)⁻¹
def resolventDerivative (D B : CMat n) (r w : ℂ) : CMat n :=
  resolvent D B r w * B * resolvent D B r w

def traceCLM (n : Nat) : CMat n →L[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap

theorem traceCLM_val (M : CMat n) : traceCLM n M=M.trace := rfl

theorem hasDerivAt_resolvent_trace (D B : CMat n) (r w : ℂ)
    (hu : IsUnit (resolventArg D B r w)) :
    HasDerivAt (fun s => (resolvent D B s w).trace) (resolventDerivative D B r w).trace r := by
  let M := resolventArg D B r w
  have hh := (((hasDerivAt_id' r).smul_const B).const_add D).const_sub (w • (1 : CMat n))
  have hi := hasFDerivAt_ringInverse (𝕜 := ℂ) hu.unit
  have hU : (hu.unit : CMat n)= M := hu.unit_spec
  rw [hU] at hi
  have hj : (↑(hu.unit⁻¹) : CMat n)= M⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse,← hU,Ring.inverse_unit]
  rw [hj] at hi
  have h := HasFDerivAt.comp_hasDerivAt_of_eq r hi hh (show M = w • (1:CMat n) - (D+r • B) from rfl)
  have hc := HasFDerivAt.comp_hasDerivAt r (traceCLM n).hasFDerivAt h
  convert hc using 1
  · funext t
    simp only [Function.comp_apply,traceCLM_val,resolvent,resolventArg,← Matrix.nonsing_inv_eq_ringInverse]
  · simp only [neg_apply,ContinuousLinearMap.mulLeftRight_apply,
      one_smul,mul_neg,neg_mul,neg_neg,M,resolvent,resolventDerivative]
    rfl

theorem continuous_resolventArg (D B : CMat n) :
    Continuous (fun p : ℂ × ℂ => resolventArg D B p.1 p.2) := by
  unfold resolventArg
  fun_prop

theorem isOpen_resolvent (D B : CMat n) :
    IsOpen {p : ℂ × ℂ | IsUnit (resolventArg D B p.1 p.2)} :=
  Units.isOpen.preimage (continuous_resolventArg D B)

theorem continuousOn_resolvent (D B : CMat n) :
    ContinuousOn (fun p : ℂ × ℂ => resolvent D B p.1 p.2)
      {p : ℂ × ℂ | IsUnit (resolventArg D B p.1 p.2)} := by
  intro p hp
  change IsUnit (resolventArg D B p.1 p.2) at hp
  have hi := NormedRing.inverse_continuousAt hp.unit
  rw [hp.unit_spec] at hi
  rw [show (fun p : ℂ × ℂ => resolvent D B p.1 p.2) =
      Ring.inverse ∘ (fun p : ℂ × ℂ => resolventArg D B p.1 p.2) from funext (fun z =>
        Matrix.nonsing_inv_eq_ringInverse (A := resolventArg D B z.1 z.2))]
  exact (hi.comp (f := fun z : ℂ × ℂ => resolventArg D B z.1 z.2)
    (continuous_resolventArg D B).continuousAt).continuousWithinAt

theorem continuousOn_resolvent_trace (D B : CMat n) :
    ContinuousOn (fun p : ℂ × ℂ => (resolvent D B p.1 p.2).trace)
      {p : ℂ × ℂ | IsUnit (resolventArg D B p.1 p.2)} :=
  (traceCLM n).continuous.comp_continuousOn (continuousOn_resolvent D B)

theorem continuousOn_resolventDerivative_trace (D B : CMat n) :
    ContinuousOn (fun p : ℂ × ℂ => (resolventDerivative D B p.1 p.2).trace)
      {p : ℂ × ℂ | IsUnit (resolventArg D B p.1 p.2)} :=
  (traceCLM n).continuous.comp_continuousOn
    (((continuousOn_resolvent D B).mul continuousOn_const).mul (continuousOn_resolvent D B))

theorem hasDerivAt_det_direction (A B : CMat n) (ha : A.det ≠ 0) :
    HasDerivAt (fun t : ℂ => (A+t • B).det) (A.det*(A⁻¹ * B).trace) 0 := by
  let Z := A⁻¹ * B
  let p : ℂ[X] := Matrix.det (1+(X:ℂ[X]) • Z.map C)
  have he (t : ℂ) : p.eval t = (1+t • Z).det := by
    unfold p
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    by_cases h : i=j <;> simp [Matrix.add_apply,Matrix.smul_apply,h] <;> ring
  have hd : p.derivative.eval 0 = Z.trace := Matrix.derivative_det_one_add_X_smul Z
  have hh := (p.hasDerivAt 0).const_mul A.det
  rw [hd] at hh
  convert hh using 1
  funext t
  rw [he,← Matrix.det_mul,Matrix.mul_add,Matrix.mul_smul,mul_one,
    Matrix.mul_nonsing_inv_cancel_left A B (isUnit_iff_ne_zero.mpr ha)]

theorem resolvent_trace_logDeriv (A : CMat n) (w : ℂ)
    (hw : (A.charpoly.eval w) ≠ 0) :
    ((w • (1:CMat n)-A)⁻¹).trace = A.charpoly.derivative.eval w / A.charpoly.eval w := by
  have hscalar (t : ℂ) : Matrix.scalar (Fin n) t = t • (1:CMat n) := by
    rw [Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]
  have he (t : ℂ) : A.charpoly.eval (w+t) = (w • (1:CMat n)-A+t • (1:CMat n)).det := by
    rw [Matrix.eval_charpoly,hscalar,add_smul]
    congr 1
    abel
  have hh : A.charpoly.eval w = (w • (1:CMat n)-A).det := by simpa using he 0
  let M : CMat n := w • 1-A
  have hD := hasDerivAt_det_direction M (1:CMat n) (hh ▸ hw)
  have hP := (A.charpoly.hasDerivAt w).comp_of_eq 0 ((hasDerivAt_id' (0:ℂ)).const_add w) (by simp)
  -- Uniqueness of the derivative compares the two polynomial expressions.
  have hP' : HasDerivAt (fun t : ℂ => A.charpoly.eval (w+t)) (A.charpoly.derivative.eval w) 0 := by
    convert hP using 1 <;> first | rfl | simp
  have hD' : HasDerivAt (fun t : ℂ => A.charpoly.eval (w+t)) (M.det*(M⁻¹).trace) 0 := by
    simp only [mul_one] at hD
    convert hD using 1
    funext t
    exact he t
  have hv := hD'.deriv.symm.trans hP'.deriv
  rw [← hv,hh]
  change (M⁻¹).trace = M.det * (M⁻¹).trace / M.det
  field_simp [show M.det ≠ 0 from hh ▸ hw]

theorem resolvent_trace_sum (A : CMat n) (w : ℂ) (hw : A.charpoly.eval w ≠ 0)
    (z : Fin n → ℂ) (hz : A.charpoly.roots = (Finset.univ : Finset (Fin n)).val.map z) :
    ((w • (1:CMat n)-A)⁻¹).trace = ∑ i, (w-z i)⁻¹ := by
  rw [resolvent_trace_logDeriv A w hw, (IsAlgClosed.splits A.charpoly).eval_derivative_div_eval_of_ne_zero hw,
    hz,Multiset.map_map]
  simp only [Function.comp_def,one_div]
  rfl

theorem resolvent_diag (D V W : CMat n) (z : Fin n → ℂ) (w : ℂ)
    (hWV : W*V=1) (hD : D=V*Matrix.diagonal z*W)
    (hw : ∀ i, w-z i≠0) :
    resolvent D (0:CMat n) 0 w = V*Matrix.diagonal (fun i => (w-z i)⁻¹)*W := by
  let P := Matrix.diagonal (fun i => w-z i)
  let Q := Matrix.diagonal (fun i => (w-z i)⁻¹)
  have hVW : V*W=1 := mul_eq_one_comm.mpr hWV
  have harg : resolventArg D (0:CMat n) 0 w=V*P*W := by
    have hh : P = w • (1 : CMat n) - Matrix.diagonal z := by
      rw [Matrix.smul_one_eq_diagonal,Matrix.diagonal_sub]
    rw [hh,resolventArg,zero_smul,add_zero,hD,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,mul_one,Matrix.smul_mul,hVW]
  have hPQ : P*Q=1 := by
    dsimp only [P,Q]
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i=>mul_inv_cancel₀ (hw i))
  have hprod : resolventArg D (0:CMat n) 0 w * (V*Q*W)=1 := by
    rw [harg]
    calc
      _ = V * (P * (W * V) * Q) * W := by simp only [mul_assoc]
      _ = _ := by rw [hWV,mul_one,hPQ,mul_one,hVW]
  exact Matrix.inv_eq_right_inv hprod

theorem resolventDerivative_diag (D B V W : CMat n) (z : Fin n → ℂ) (w : ℂ)
    (hWV : W*V=1) (hD : D=V*Matrix.diagonal z*W)
    (hw : ∀ i, w-z i≠0) :
    (resolventDerivative D B 0 w).trace = ∑ i, (W*B*V) i i/(w-z i)^2 := by
  have hi : resolvent D B 0 w = V * Matrix.diagonal (fun i => (w-z i)⁻¹)*W := by
    convert resolvent_diag D V W z w hWV hD hw using 1
    unfold resolvent resolventArg
    simp
  unfold resolventDerivative
  rw [hi]
  let P := Matrix.diagonal (fun i => (w-z i)⁻¹)
  change ((V*P*W)*B*(V*P*W)).trace = _
  have he : (V*P*W)*B*(V*P*W) = V*(P*(W*B*V)*P)*W := by
    simp only [mul_assoc]
  rw [he,Matrix.trace_mul_comm,← mul_assoc W V,hWV,one_mul]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change (P*(W*B*V)*P) i i = _
  simp only [P,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [div_eq_mul_inv,← inv_pow,pow_two]
  ring

end
end PPT.Concrete

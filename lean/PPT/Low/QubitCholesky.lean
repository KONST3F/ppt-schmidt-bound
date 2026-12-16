import PPT.Low.QubitMin
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The determinant-one parameter set is precisely the set used for
positive two-qubit filters: explicit triangular factors and inverses.
The entries are indexed by Bool to match the verified Bell algebra.
-/

namespace PPT.Low
open Matrix
open scoped BigOperators ComplexConjugate

noncomputable section

abbrev QubitMat := Matrix Bool Bool ℂ

def mat (a b c d : ℂ) : QubitMat :=
  fun i j => if i then if j then d else c else if j then b else a

theorem mat_mul (a b c d e f g h : ℂ) :
    mat a b c d * mat e f g h =
      mat (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,mat] <;> ring

theorem mat_ct (a b c d : ℂ) :
    (mat a b c d)ᴴ = mat (star a) (star c) (star b) (star d) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem mat_one : mat 1 0 0 1 = (1 : QubitMat) := by
  ext i j
  cases i <;> cases j <;> rfl

def detTwo (M : QubitMat) : ℂ := M false false*M true true - M false true*M true false

theorem mat_det (a b c d : ℂ) : detTwo (mat a b c d)=a*d-b*c := rfl

theorem detTwo_prod (A B : QubitMat) : detTwo (A*B)=detTwo A*detTwo B := by
  have E (M : QubitMat) : M = mat (M false false) (M false true) (M true false) (M true true) := by
    ext i j
    cases i <;> cases j <;> rfl
  have EH := congrArg detTwo (congrArg₂ (fun X Y : QubitMat => X*Y) (E A) (E B))
  rw [mat_mul,mat_det] at EH
  rw [EH]
  unfold detTwo
  ring

def offdiag (p : FilterParam) : ℂ := ⟨p 2,p 3⟩

def paramMatrix (p : FilterParam) : QubitMat :=
  mat (p 0) (offdiag p) (star (offdiag p)) (p 1)

def readParam (A : QubitMat) : FilterParam := fun i =>
  if i=0 then (A false false).re else if i=1 then (A true true).re
  else if i=2 then (A false true).re else (A false true).im

private theorem norm_offdiag (p : FilterParam) : (offdiag p)*star (offdiag p) =
    ((p 2)^2+(p 3)^2 : ℝ) := by
  rw [Complex.star_def,Complex.mul_conj]
  show ((Complex.normSq (offdiag p) : ℝ) : ℂ) = _
  rw [Complex.normSq_apply]
  unfold offdiag
  push_cast
  ring

theorem det_param (p : FilterParam) :
    detTwo (paramMatrix p) = (p 0*p 1-(p 2)^2-(p 3)^2 : ℝ) := by
  rw [paramMatrix,mat_det,norm_offdiag]
  push_cast
  ring

theorem param_ct (p : FilterParam) : (paramMatrix p)ᴴ = paramMatrix p := by
  rw [paramMatrix,mat_ct]
  simp [Complex.star_def,Complex.conj_ofReal]

theorem read_after_param (A : QubitMat) (h : Aᴴ=A) : paramMatrix (readParam A)=A := by
  have hd (i : Bool) : star (A i i) = A i i := congrFun (congrFun h i) i
  have hdiag (i : Bool) : ((A i i).re : ℂ) = A i i := by
    have H := Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hd i)
    apply Complex.ext
    · simp
    · rwa [Complex.ofReal_im,eq_comm]
  have hcross : star (A false true) = A true false := congrFun (congrFun h true) false
  ext i j
  cases i <;> cases j <;> simp [paramMatrix,readParam,mat,offdiag,hdiag,hcross]

theorem read_det_one (A : QubitMat) (hH : Aᴴ=A) (hd : detTwo A=1)
    (h0 : 0 ≤ (A false false).re) (h1 : 0 ≤ (A true true).re) :
    detOne (readParam A) := by
  refine ⟨?_,?_,?_⟩
  · simpa [readParam] using h0
  · simpa [readParam] using h1
  · have h := det_param (readParam A)
    rw [read_after_param A hH,hd] at h
    exact_mod_cast h.symm

def diagScale (p : FilterParam) : ℂ := Real.sqrt (p 0)
def triangular (p : FilterParam) : QubitMat :=
  mat (diagScale p) (offdiag p/diagScale p) 0 (1/diagScale p)

def triangularInverse (p : FilterParam) : QubitMat :=
  mat (1/diagScale p) (-(offdiag p/diagScale p)) 0 (diagScale p)

private theorem param0_positive {p : FilterParam} (h : detOne p) : 0 < p 0 := by
  obtain ⟨ha,hb,hd⟩ := h
  by_contra! h'
  have he : p 0=0 := le_antisymm h' ha
  nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]

private theorem diagScale_nz {p : FilterParam} (h : detOne p) : diagScale p≠0 := by
  unfold diagScale
  exact_mod_cast (Real.sqrt_ne_zero'.mpr (param0_positive h))

private theorem diagScale_sq {p : FilterParam} (h : detOne p) : (diagScale p)^2=(p 0 : ℂ) := by
  unfold diagScale
  exact_mod_cast Real.sq_sqrt (param0_positive h).le

theorem triangular_det {p : FilterParam} (h : detOne p) : detTwo (triangular p)=1 := by
  have hn := diagScale_nz h
  rw [triangular,mat_det]
  field_simp; ring

theorem triangular_inverse {p : FilterParam} (h : detOne p) :
    triangularInverse p*triangular p=1 ∧ triangular p*triangularInverse p=1 := by
  have hn := diagScale_nz h
  constructor <;> rw [triangular,triangularInverse,mat_mul,← mat_one] <;> congr 1 <;> field_simp <;> ring

theorem triangular_gram {p : FilterParam} (h : detOne p) : (triangular p)ᴴ*triangular p=paramMatrix p := by
  have hn := diagScale_nz h
  have hs := diagScale_sq h
  have hw : (p 0*p 1-(p 2)^2-(p 3)^2 : ℝ)=1 := h.2.2
  have hW : (p 0 : ℂ)*(p 1 : ℂ) - (p 2 : ℂ)^2 - (p 3 : ℂ)^2=1 := by
    exact_mod_cast hw
  have hr : star (diagScale p)=diagScale p := by
    rw [diagScale,Complex.star_def,Complex.conj_ofReal]
  have hd (z : ℂ) : star (z/diagScale p) = (star z)/diagScale p := by
    rw [star_div₀,hr]
  rw [triangular,mat_ct,mat_mul,paramMatrix]
  simp only [hd,star_zero,star_one,hr,zero_mul,mul_zero,add_zero]
  congr 1
  · simpa only [pow_two] using hs
  · field_simp
  · field_simp
  · field_simp
    have t := norm_offdiag p
    rw [mul_comm (offdiag p) (star (offdiag p))] at t
    rw [t]
    push_cast
    linear_combination -hW - (p 1 : ℂ)*hs

end
end PPT.Low

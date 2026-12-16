import PPT.Low.QubitStationary

/-! The three explicit basis changes certify scalar reduced matrices. -/
namespace PPT.Low
open Matrix
open scoped BigOperators Kronecker ComplexConjugate

noncomputable section

def putSide (side i a : Bool) : QubitPair := if side then (a,i) else (i,a)

def reduceQubit (side : Bool) (R : PairMat) : QubitMat :=
  fun i j => R (putSide side i false) (putSide side j false) +
    R (putSide side i true) (putSide side j true)

theorem mass_partial (R : PairMat) (side j : Bool) : mass R side j = (reduceQubit side R j j).re := by
  cases side <;> cases j <;> simp [mass, reduceQubit, getSide, putSide, Fintype.sum_prod_type,
    Complex.add_re, add_comm]

theorem partial_ct (R : PairMat) (side : Bool) (hR : Rᴴ=R) : (reduceQubit side R)ᴴ=reduceQubit side R := by
  have E (i j : QubitPair) : star (R j i)=R i j := congrFun (congrFun hR i) j
  ext i j
  simp only [reduceQubit, Matrix.conjTranspose_apply, star_add,E]

theorem partial_apply_rotation (R : PairMat) (side : Bool) (U : QubitMat) :
    reduceQubit side ((atSide side Uᴴ)*R*(atSide side U)) = Uᴴ*(reduceQubit side R)*U := by
  ext i j
  cases side <;> cases i <;> cases j <;>
    simp [reduceQubit,putSide,atSide,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fintype.sum_prod_type] <;> ring

theorem partial_rotated (R : PairMat) (side : Bool) (p : FilterParam × FilterParam) (U : QubitMat) :
    reduceQubit side (rotated R side p U) = Uᴴ*(reduceQubit side (filtered R p))*U := by
  unfold rotated rotatedFilter
  rw [Matrix.conjTranspose_mul,atSide_ct,Matrix.conjTranspose_conjTranspose]
  rw [show atSide side Uᴴ * inputFilter p * R * ((inputFilter p)ᴴ * atSide side U) =
      atSide side Uᴴ * filtered R p * atSide side U by simp [filtered,Matrix.mul_assoc]]
  exact partial_apply_rotation ..

def halfScale : ℂ := Real.sqrt (1/2 : ℝ)

theorem halfScale_bar : star halfScale = halfScale := by rw [halfScale,Complex.star_def,Complex.conj_ofReal]

theorem halfScale_sq : halfScale^2=(1/2:ℂ) := by
  unfold halfScale
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

def realAxis : QubitMat := mat halfScale halfScale halfScale (-halfScale)

def imagAxis : QubitMat := mat halfScale halfScale (Complex.I*halfScale) (-(Complex.I*halfScale))

theorem realAxis_unitary : QUnitary realAxis := by
  unfold QUnitary realAxis
  rw [mat_ct]
  simp only [halfScale_bar,star_neg]
  rw [mat_mul,← mat_one]
  constructor <;> congr 1 <;> ring_nf <;> norm_num [halfScale_sq]

theorem imagAxis_unitary : QUnitary imagAxis := by
  unfold QUnitary imagAxis
  have J : star Complex.I = -Complex.I := Complex.conj_I
  simp only [mat_ct,star_mul,star_neg,J,halfScale_bar,mat_mul,← mat_one]
  constructor <;> congr 1 <;> ring_nf <;> norm_num [Complex.I_sq,halfScale_sq]

private theorem mat_entries (A : QubitMat) :
    A = mat (A false false) (A false true) (A true false) (A true true) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem realAxis_diag_difference (A : QubitMat) :
    (realAxisᴴ*A*realAxis) false false - (realAxisᴴ*A*realAxis) true true =
      A false true + A true false := by
  let a := A false false
  let b := A false true
  let c := A true false
  let d := A true true
  have hA : A = mat a b c d := mat_entries A
  suffices H : (realAxisᴴ*(mat a b c d)*realAxis) false false -
      (realAxisᴴ*(mat a b c d)*realAxis) true true = b+c by
    simpa only [←hA] using H
  unfold realAxis
  rw [mat_ct]
  simp only [halfScale_bar,star_neg,mat_mul]
  simp only [mat,ite_true,Bool.false_eq_true,ite_false]
  linear_combination 2*(b+c)*halfScale_sq

theorem imagAxis_diag_difference (A : QubitMat) :
    (imagAxisᴴ*A*imagAxis) false false - (imagAxisᴴ*A*imagAxis) true true =
      Complex.I * (A false true - A true false) := by
  let a := A false false
  let b := A false true
  let c := A true false
  let d := A true true
  have hA : A = mat a b c d := mat_entries A
  suffices H : (imagAxisᴴ*(mat a b c d)*imagAxis) false false -
      (imagAxisᴴ*(mat a b c d)*imagAxis) true true = Complex.I*(b-c) by
    simpa only [←hA] using H
  unfold imagAxis
  have J : star Complex.I = -Complex.I := Complex.conj_I
  simp only [mat_ct,star_mul,star_neg,J,halfScale_bar,mat_mul]
  simp only [mat,ite_true,Bool.false_eq_true,ite_false]
  linear_combination 2*Complex.I*(b-c)*halfScale_sq

theorem scalar_from_mass_balance (A : QubitMat) (hA : Aᴴ=A)
    (h : ∀ U : QubitMat, QUnitary U → ((Uᴴ*A*U) false false).re =
      ((Uᴴ*A*U) true true).re) :
    A=scalar Bool (A false false) := by
  have H (i j : Bool) : star (A j i)=A i j := congrFun (congrFun hA i) j
  have h0 := h 1 (by simp [QUnitary])
  simp only [Matrix.conjTranspose_one,one_mul,mul_one] at h0
  have h1 := h realAxis realAxis_unitary
  have h2 := h imagAxis imagAxis_unitary
  have hR := congrArg Complex.re (realAxis_diag_difference A)
  have hI := congrArg Complex.re (imagAxis_diag_difference A)
  have hx : (A false true).re=0 := by
    rw [Complex.sub_re, h1, sub_self, ← H true false,Complex.add_re, Complex.star_def,Complex.conj_re] at hR
    linarith
  have hy : (A false true).im=0 := by
    rw [Complex.sub_re,h2,sub_self, ← H true false] at hI
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
      Complex.sub_im,Complex.star_def,Complex.conj_im] at hI
    linarith
  have off : A false true=0 := Complex.ext (by simpa using hx) (by simpa using hy)
  have diagI (i : Bool) : (A i i).im=0 := Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using H i i)
  have diag : A true true=A false false := Complex.ext h0.symm (by rw [diagI,diagI])
  ext i j
  cases i <;> cases j <;> simp [Matrix.scalar_apply,Matrix.diagonal,off,diag,← H true false]

theorem min_gives_scalar_marginal (R : PairMat) (hR : Rᴴ=R) (hn : QuadraticNonneg R) (side : Bool)
    {p : FilterParam × FilterParam} (h₁ : detOne p.1) (h₂ : detOne p.2)
    (hm : ∀ q : FilterParam × FilterParam, detOne q.1 → detOne q.2 → score R p ≤ score R q) :
    reduceQubit side (filtered R p) = scalar Bool (reduceQubit side (filtered R p) false false) := by
  apply scalar_from_mass_balance
  · apply partial_ct
    rw [filtered,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hR,Matrix.mul_assoc]
  · intro U hU
    have H := min_gives_equal_masses R hn side h₁ h₂ hm hU
    rwa [mass_partial,mass_partial,partial_rotated] at H

end
end PPT.Low

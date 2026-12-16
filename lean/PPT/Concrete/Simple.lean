import PPT.Concrete.Charpoly
import PPT.Concrete.Stable
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Order.Interval.Set.Infinite

/-!
# Density of simple-spectrum complex matrices

For the affine path from a matrix to a fixed diagonal matrix with
distinct entries, the resultant of the characteristic polynomial
and its derivative is a polynomial in the path parameter. It does
not vanish at the fixed endpoint, hence its real zeros cannot fill
any interval around the starting point.
-/

namespace PPT.Concrete

open Set Metric Matrix Polynomial
open scoped BigOperators Polynomial
noncomputable section

variable {n : Nat}

theorem charpoly_separable_iff_resultant (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.Separable ↔ Polynomial.resultant A.charpoly A.charpoly.derivative n (n-1) ≠ 0 := by
  have hn : A.charpoly.natDegree = n := (Matrix.charpoly_natDegree_eq_dim A).trans (Fintype.card_fin n)
  have hm : A.charpoly.derivative.natDegree = n-1 := by rw [Polynomial.natDegree_derivative, hn]
  have h := Polynomial.resultant_eq_zero_iff (f := A.charpoly) (g := A.charpoly.derivative)
  change Polynomial.resultant A.charpoly A.charpoly.derivative
    A.charpoly.natDegree A.charpoly.derivative.natDegree = 0 ↔ _ at h
  rw [hn,hm] at h
  unfold Polynomial.Separable
  exact ⟨fun hc hres => (h.mp hres).2 hc,
    fun hn => by_contra fun hc => hn (h.mpr ⟨Or.inl A.charpoly_monic.ne_zero, hc⟩)⟩

def pencilAlong (A B : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A + t • (B - A)

def pathPolynomial (A B : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] :=
  let M : Matrix (Fin n) (Fin n) ℂ[X] := A.map C + (X : ℂ[X]) • (B - A).map C
  Polynomial.resultant M.charpoly M.charpoly.derivative n (n-1)

theorem pathPolynomial_eval (A B : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    (pathPolynomial A B).eval t =
      Polynomial.resultant (pencilAlong A B t).charpoly (pencilAlong A B t).charpoly.derivative n (n-1) := by
  let M : Matrix (Fin n) (Fin n) ℂ[X] := A.map C + (X : ℂ[X]) • (B - A).map C
  let e := Polynomial.evalRingHom t
  change e (Polynomial.resultant M.charpoly M.charpoly.derivative n (n-1)) = _
  rw [← Polynomial.resultant_map_map _ _ _ _ e, ← Polynomial.derivative_map, ← Matrix.charpoly_map]
  have he : M.map e = pencilAlong A B t := by
    ext i j
    simp [M,e,pencilAlong,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply]
  rw [he]

theorem reference_simple (n : Nat) :
    (Matrix.diagonal (fun i : Fin n => (i.val : ℂ))).charpoly.Separable := by
  rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
  intro i j h
  exact Fin.ext (Nat.cast_injective h)

theorem simple_within_open (A : Matrix (Fin n) (Fin n) ℂ)
    {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U) (hA : A ∈ U) :
    ∃ B ∈ U, B.charpoly.Separable := by
  let D := Matrix.diagonal (fun i : Fin n => (i.val : ℂ))
  let p := pathPolynomial A D
  have h1 : p.eval 1 ≠ 0 := by
    change (pathPolynomial A D).eval (1 : ℂ) ≠ 0
    rw [pathPolynomial_eval, show pencilAlong A D 1 = D by simp [pencilAlong]]
    exact (charpoly_separable_iff_resultant D).mp (reference_simple n)
  have hpn : p ≠ 0 := fun h => h1 (by simp [h])
  let T : Set ℝ := {t | pencilAlong A D (t : ℂ) ∈ U}
  have hT : IsOpen T := hU.preimage (by unfold pencilAlong; fun_prop)
  have h0 : (0 : ℝ) ∈ T := by simpa [T, pencilAlong] using hA
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hT 0 h0
  have hFin : Set.Finite {t : ℝ | p.IsRoot (t : ℂ)} :=
    (Polynomial.finite_setOfPred_isRoot hpn).preimage Complex.ofReal_injective.injOn
  have hfind : ∃ t : ℝ, t ∈ T ∧ ¬ p.IsRoot (t : ℂ) := by
    by_contra! h
    have him : Set.Ioo (-ε) ε ⊆ {t : ℝ | p.IsRoot (t : ℂ)} := by
      intro t ht
      apply h t
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    exact (Set.Ioo_infinite (neg_lt_self hε)).not_finite (hFin.subset him)
  obtain ⟨t,ht,hr⟩ := hfind
  refine ⟨pencilAlong A D (t : ℂ),ht,?_⟩
  apply (charpoly_separable_iff_resultant _).mpr
  rw [← pathPolynomial_eval]
  exact hr

/-- A simple complex matrix admits the concrete diagonalization used by the
resolvent, using the same labels as the trace and determinant identities. -/
theorem diagonalize_simple (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.charpoly.Separable) :
    ∃ (V W : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ),
      V * W = 1 ∧ W * V = 1 ∧ A = V * Matrix.diagonal z * W ∧
      (∀ j, PPT.Singular.HasEigenvalue A (z j)) ∧
      A.charpoly = ∏ j, (X - C (z j)) ∧
      PPT.Trace.tr (PPT.Frame.fin n) A = PPT.sigma z ∧
      PPT.Inertia.traceSq A = PPT.sigma (fun i => z i * z i) := by
  obtain ⟨z,hz,hχ,ht,hs⟩ := labelled_charpoly A
  have hj : Function.Injective z := by
    rwa [hχ, Polynomial.separable_prod_X_sub_C_iff] at hA
  have hvec (j : Fin n) : ∃ v, Module.End.HasEigenvector (Matrix.toLin' A) (z j) v :=
    ((matrixEigen_iff _ _).mp (hz j)).exists_hasEigenvector
  choose v hv using hvec
  have hi := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) z hj v hv
  let V : Matrix (Fin n) (Fin n) ℂ := fun i j => v j i
  have hdet : V.det ≠ 0 := by
    intro hd
    obtain ⟨w,hn,hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have he : ∑ i, w i • v i = 0 := by
      funext i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, V, mul_comm]
        using congrFun hw i
    exact hn (funext ((Fintype.linearIndependent_iff.mp hi) w he))
  have hunit := isUnit_iff_ne_zero.mpr hdet
  have hAV : A * V = V * Matrix.diagonal z := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have he := congrFun (hv j).apply_eq_smul i
    change (A *ᵥ v j) i = z j * v j i at he
    simpa only [Matrix.mulVec, dotProduct, V, mul_comm] using he
  refine ⟨V,V⁻¹,z,Matrix.mul_nonsing_inv V hunit,Matrix.nonsing_inv_mul V hunit,?_,hz,hχ,ht,hs⟩
  rw [← hAV, Matrix.mul_nonsing_inv_cancel_right _ _ hunit]

end
end PPT.Concrete


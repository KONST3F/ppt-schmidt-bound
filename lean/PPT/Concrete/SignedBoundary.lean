import PPT.Concrete.BoundaryPairing
import PPT.Concrete.SpectralContour
import PPT.Concrete.PrimitiveSector
import PPT.Concrete.Charpoly

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators Polynomial
open Complex Metric Set Polynomial
open PPT.Finite PPT.Finite.Phase PPT.Inertia
open PPT.Bridge.Harmonics

noncomputable section
local instance {p : Prop} : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 1500000

variable {n : Nat}

theorem roots_of_char_product (D : CMat n) (z : Fin n → ℂ)
    (hz : D.charpoly = ∏ j, (X-C (z j))) :
    D.charpoly.roots=(Finset.univ : Finset (Fin n)).val.map z := by
  have hn := D.charpoly_monic.ne_zero
  rw [hz] at hn ⊢
  rw [Polynomial.roots_prod _ _ hn]
  simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton]

def spectralLabels (D : CMat n) : Fin n → ℂ := Classical.choose (labelled_charpoly D)

theorem spectralLabels_eigen (D : CMat n) (j : Fin n) :
    PPT.Singular.HasEigenvalue D (spectralLabels D j) :=
  (Classical.choose_spec (labelled_charpoly D)).1 j

theorem spectralLabels_roots (D : CMat n) :
    D.charpoly.roots=(Finset.univ : Finset (Fin n)).val.map (spectralLabels D) :=
  roots_of_char_product D _ (Classical.choose_spec (labelled_charpoly D)).2.1

theorem spectralLabels_square (D : CMat n) :
    traceSq D=PPT.sigma (fun i=>spectralLabels D i*spectralLabels D i) :=
  (Classical.choose_spec (labelled_charpoly D)).2.2.2

theorem chart_zero (c e Q ρ : ℝ) (hp : 0<ρ) : (0:ℂ) ∈ chartSet c e Q ρ := by
  have hh := chartMap_on c e Q ρ hp (0:ℂ) (by simp)
  dsimp only at hh
  rw [chartMap_zero] at hh
  exact hh

theorem shift_mathlib (D B : CMat n) (r : ℂ) : shifted D B r = D+r • B := rfl

theorem mul_mathlib (A B : CMat n) :
    PPT.Trace.mul (PPT.Frame.fin n) A B=A*B := by
  apply Matrix.ext
  intro i j
  change PPT.total (List.finRange n) (fun k=>A i k*B k j) = _
  rw [Matrix.mul_apply, total_fin_C]

theorem diag_mathlib (z : Fin n → ℂ) :
    PPT.Bridge.Exchange.diagonal z = Matrix.diagonal z := by
  ext i j
  simp [PPT.Bridge.Exchange.diagonal,Matrix.diagonal]

theorem eye_mathlib : PPT.Singular.eye n ℂ = (1:CMat n) := by
  ext i j
  simp [PPT.Singular.eye,Matrix.one_apply]

theorem leading_basis_roots (D V W : CMat n) (z : Fin n → ℂ)
    (hWV : W*V=1) (hD : D=V*Matrix.diagonal z*W) :
    D.charpoly.roots=(Finset.univ : Finset (Fin n)).val.map z := by
  have hn : V.det ≠ 0 := by
    have hh := congrArg Matrix.det hWV
    rw [Matrix.det_mul,Matrix.det_one] at hh
    intro hz
    rw [hz,mul_zero] at hh
    exact zero_ne_one hh
  apply roots_of_char_product
  rw [Matrix.charpoly_eq_of_mul_eq_mul (A:=D) (B:=Matrix.diagonal z) (P:=V) hn,Matrix.charpoly_diagonal]
  rw [hD,mul_assoc _ W V,hWV,mul_one]

theorem leading_basis_eigen (D V W : CMat n) (z : Fin n → ℂ)
    (hWV : W*V=1) (hD : D=V*Matrix.diagonal z*W) :
    ∀ i, PPT.Singular.HasEigenvalue D (z i) := by
  apply (PPT.Inertia.diagonal_data D V W z _ _).1
  · rw [mul_mathlib,eye_mathlib]
    exact hWV
  · let Q : CMat n := PPT.Bridge.Exchange.diagonal z
    let B : CMat n := PPT.Trace.mul (PPT.Frame.fin n) Q W
    have h1 : B=Matrix.diagonal z*W := by
      change (PPT.Trace.mul (PPT.Frame.fin n) Q W : CMat n) = _
      exact (mul_mathlib Q W).trans
        (congrArg (fun X : CMat n => X*W) (diag_mathlib z))
    exact (hD.trans (mul_assoc V (Matrix.diagonal z) W)).trans
      ((congrArg (fun X : CMat n => V*X) h1).symm.trans (mul_mathlib V B).symm)

/-- Uniform shifted-disk primitives, constructed without assuming
that the parameter-dependent pencil has simple spectrum. -/
theorem signed_uniform_support (D B V W : CMat n) (lam : Fin n → ℂ) (hn : 0<n)
    (hWV : W*V=1) (hD : D=V*Matrix.diagonal lam*W) :
    UniformSupport complexCoordinates D B
      (spectrumModes complexCoordinates (List.finRange n)
        (fun i => positiveSide (lam i).re) lam (diagonalWeights V W B)) := by
  intro a ρ c e Q off hρ _ hsec
  let U := outerRadius ρ off
  let z (r : ℂ) := spectralLabels (D+r • B)
  let d := spectrumModes complexCoordinates (List.finRange n)
        (fun i => positiveSide (lam i).re) lam (diagonalWeights V W B)
  let g (b : Bool) (j : Nat) := primitive b (j+1)
  let G (b : Bool) (j : Nat) := spectralContour D B (contourCenter b a U) (contourRadius a U) (g b j)
  have hc0 : (0:ℂ)∈chartSet c e Q ρ := chart_zero c e Q ρ hρ
  have hC {r : ℂ} (hr : r∈chartSet c e Q ρ) (ν : ℂ)
      (hν : PPT.Singular.HasEigenvalue (D+r • B) ν) :
      Geometry.Sector a U (magnitude ν.re) (ν.im^2) (Complex.normSq r) := by
    have ht := hsec r hr ν (by rwa [shift_mathlib])
    change Geometry.Sector a U (magnitude ν.re) (ν.im^2) (Geometry.sqNorm r.re r.im) at ht
    rw [show Geometry.sqNorm r.re r.im=Complex.normSq r from by
      simp only [Geometry.sqNorm,Complex.normSq_apply,pow_two]] at ht
    exact ht
  have hN : ∀ r ∈ chartSet c e Q ρ, ∀ i : Fin n,
      a ≤ magnitude (z r i).re ∧ Complex.normSq (z r i)≤1+U := by
    intro r hr i
    have ht := hC hr (z r i) (spectralLabels_eigen _ i)
    refine ⟨ht.real,?_⟩
    rw [Complex.normSq_apply]
    have hw := ht.disk
    rw [← pow_two (magnitude _),(magnitude_laws _).2.2.2.1,pow_two,pow_two] at hw
    linarith [ht.radius.le]
  have hseed := hC hc0 _ (spectralLabels_eigen (D+(0:ℂ) • B) ⟨0,hn⟩)
  have ha := hseed.pos
  have hU := le_trans hseed.radius.nn hseed.radius.le
  have hball (b : Bool) (j : Nat) :
      DifferentiableOn ℂ (g b j) (closedBall (contourCenter b a U) (contourRadius a U)) :=
    (primitive_diffOn b (j+1)).mono (contour_half ha hU b)
  have hzFacts (b : Bool) (r : ℂ) (hr : r∈chartSet c e Q ρ) (i : Fin n) :=
    contour_exists_side ha hU b (hN r hr i).1 (hN r hr i).2
  have hContour (b : Bool) (r : ℂ) (hr : r∈chartSet c e Q ρ) :
      ∀ w ∈ sphere (contourCenter b a U) (contourRadius a U), IsUnit (resolventArg D B r w) :=
    contour_unit_of_roots D B r _ _ (z r) (spectralLabels_roots _) (fun i=>(hzFacts b r hr i).2)
  change CauchySupport complexCoordinates D B d c e Q ρ
  apply real_pairing_support D B d c e Q ρ hρ z g G
  · intro b j r hr
    exact (spectralContour_derivative D B r _ _ (g b j) (contour_positive ha hU) (signHalf_open b)
      (primitive_diffOn b (j+1)).continuousOn
      (sphere_subset_closedBall.trans (contour_half ha hU b)) (hContour b r hr)).differentiableAt.differentiableWithinAt
  · intro b j
    have hl (i : Fin n) : Geometry.Sector a U (magnitude (lam i).re) ((lam i).im^2)
      (Complex.normSq 0) :=
      hC hc0 _ (by simpa using leading_basis_eigen D V W lam hWV hD i)
    have hF (i : Fin n) := contour_exists_side ha hU b (hl i).real (z:=lam i)
      (by have hw := (hl i).disk
          rw [← pow_two (magnitude _),(magnitude_laws _).2.2.2.1] at hw
          simp only [Complex.normSq_apply,Complex.zero_re,Complex.zero_im,mul_zero,add_zero] at hw
          rw [Complex.normSq_apply]
          nlinarith [hU])
    have hd' := spectralContour_derivative_diag D B V W lam _ _ (g b j) (contour_positive ha hU)
      (hball b j) (signHalf_open b) (primitive_diffOn b (j+1)).continuousOn
      (sphere_subset_closedBall.trans (contour_half ha hU b))
      hWV hD (fun i=>(hF i).2) (hContour b 0 hc0)
    convert hd' using 1
    unfold d spectrumModes
    rw [cplx_read,total_fin_C]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : b=positiveSide (lam i).re
    · have hp : lam i ∈ signHalf b := by
        change 0<(eps b*lam i).re
        rw [oriented_magnitude b h]
        exact ha.trans_le (hl i).real
      rw [ite_eq_left h,ite_eq_left ((hF i).1.mpr h)]
      have hh := (primitive_deriv b (j+1) hp).deriv
      change _ = (W*B*V) i i * deriv (primitive b (j+1)) (lam i)
      rw [hh]
      unfold diagonalWeights PPT.Finite.Phase.coefficient
      rw [mul_mathlib,mul_mathlib,← mul_assoc]
      ring
    · rw [ite_eq_right h,ite_eq_right (not_congr (hF i).1 |>.mpr h)]
  · intro b j r hr
    unfold G
    rw [spectralContour_value D B r _ _ _ (contour_positive ha hU)
      (hball b j) (z r) (spectralLabels_roots _) (fun i=>(hzFacts b r hr i).2)]
    exact Finset.sum_congr rfl fun i _=> by rw [(hzFacts b r hr i).1]; split_ifs <;> rfl
  · intro w hw
    let r := chartMap (chartCenter c e Q) ρ w
    have hr : r∈chartSet c e Q ρ := chartMap_on c e Q ρ hρ w hw.le
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [shift_mathlib]
      exact spectralLabels_eigen _ i
    · rw [shift_mathlib]
      exact spectralLabels_square _
    · intro i
      have hh := (hN r hr i).1
      have hnon : (z r i).re≠0 := by intro h; rw [h] at hh; simp [magnitude] at hh; linarith
      exact primitive_segment w (z r i) hw hnon

end
end PPT.Concrete

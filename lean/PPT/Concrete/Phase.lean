import PPT.Concrete.Columns

/-! Rotating a coefficient letter and its weight by inverse phases leaves
both the physical PPT density and the spectral-disk condition intact. -/
namespace PPT.Concrete

open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {m n : Nat}

theorem phase_preserves_weight {a u : ℂ} (h : Complex.normSq u = 1) :
    Complex.normSq (star u * a) = Complex.normSq a := by
  rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, h, one_mul]

theorem rephase_density (a u : Fin m → ℂ) (Y : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ i, Complex.normSq (u i) = 1) :
    assembledDensity (fun i => star (u i) * a i) (fun i => u i • Y i) = assembledDensity a Y := by
  rw [assembledDensity_eq, assembledDensity_eq]
  have h (i : Fin m) : (star (u i) * a i) • (u i • Y i) = a i • Y i := by
    rw [smul_smul]
    have he : star (u i) * a i * u i = a i := by
      calc
        star (u i) * a i * u i = a i * (u i * star (u i)) := by ring
        _ = a i := by rw [Complex.star_def, Complex.mul_conj, hu i, Complex.ofReal_one, mul_one]
    rw [he]
  simp only [h]

theorem rephase_disk (u : Fin m → ℂ) (Y : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ i, Complex.normSq (u i) = 1) (hD : PPT.Inertia.DiskTest Y) :
    PPT.Inertia.DiskTest (fun i => u i • Y i) := by
  intro w z h
  let w' := fun i => w i*u i
  have he : PPT.Singular.combination (List.finRange m) (fun i => u i • Y i) w =
      PPT.Singular.combination (List.finRange m) Y w' := by
    rw [← combined_eq, ← combined_eq]
    unfold combined w'
    simp only [smul_smul]
    rfl
  have ht := hD w' z (he ▸ h)
  rw [normSq_mass] at ht ⊢
  have hm : mass w' = mass w := by simp [mass,w',Complex.normSq_mul,hu]
  rwa [hm] at ht

theorem traceSq_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    PPT.Inertia.traceSq A = (A*A).trace := by
  unfold PPT.Inertia.traceSq
  rw [mul_fin, tr_fin]

theorem traceSq_smul (b : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    PPT.Inertia.traceSq (b • A) = b^2 * PPT.Inertia.traceSq A := by
  rw [traceSq_eq, traceSq_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, pow_two]

theorem eigenvalue_smul (b : ℂ) {A : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (h : PPT.Singular.HasEigenvalue A z) : PPT.Singular.HasEigenvalue (b • A) (b*z) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,fun i => ?_⟩
  rw [sigma_sum]
  have h' := he i
  rw [sigma_sum] at h'
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, h']

theorem trace_spectrum_smul (b : ℂ) {A : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (h : PPT.Trace.tr (PPT.Frame.fin n) A = PPT.sigma z) :
    PPT.Trace.tr (PPT.Frame.fin n) (b • A) = PPT.sigma (fun i => b*z i) := by
  rw [tr_fin, Matrix.trace_smul, smul_eq_mul, ← tr_fin, h, sigma_sum, sigma_sum, Finset.mul_sum]

theorem traceSq_spectrum_smul (b : ℂ) {A : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (h : PPT.Inertia.traceSq A = PPT.sigma (fun i => z i*z i)) :
    PPT.Inertia.traceSq (b • A) = PPT.sigma (fun i => (b*z i)*(b*z i)) := by
  rw [traceSq_smul, h, sigma_sum, sigma_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem smul_diagonalization (b : ℂ) {A V W : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (h : A = V * Matrix.diagonal z * W) :
    b • A = V * Matrix.diagonal (fun i => b * z i) * W := by
  rw [h, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

end
end PPT.Concrete


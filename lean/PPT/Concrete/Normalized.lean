import PPT.Concrete.Prepared
import PPT.Concrete.Phase
import PPT.Concrete.Simple

/-! Any concrete trace-one PPT counterexample yields the normalized
pencil with the exact simple leading spectrum required by the
projective circle estimates. -/
namespace PPT.Concrete

open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {m d n : Nat}

structure NormalizedPencil (d : Nat) where
  m : Nat
  a : Fin (m+1) → ℂ
  Y : Fin (m+1) → Matrix (Fin d) (Fin d) ℂ
  ppt : PPT.IsPPT (assembledDensity a Y)
  disk : PPT.Inertia.DiskTest Y
  maxWeight : ∀ i, PPT.Inertia.weight complexCoordinates.toReadout a i ≤
    PPT.Inertia.weight complexCoordinates.toReadout a 0
  weight_one : PPT.Analytic.total (List.finRange (m+1))
    (PPT.Inertia.weight complexCoordinates.toReadout a) = 1
  V : Matrix (Fin d) (Fin d) ℂ
  W : Matrix (Fin d) (Fin d) ℂ
  z : Fin d → ℂ
  invertibleV : V * W = 1
  invertibleW : W * V = 1
  conjugate : Y 0 = V * Matrix.diagonal z * W
  eigen : ∀ i, PPT.Singular.HasEigenvalue (Y 0) (z i)
  trace : PPT.Trace.tr (PPT.Frame.fin d) (Y 0) = PPT.sigma z
  traceSq : PPT.Inertia.traceSq (Y 0) = PPT.sigma (fun i => z i*z i)
  phase : complexCoordinates.im (PPT.Inertia.traceSq (Y 0)) = 0
  real : 0 ≤ complexCoordinates.re (PPT.Inertia.traceSq (Y 0))

def withLead (Y : Fin (m+1) → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    Fin (m+1) → Matrix (Fin n) (Fin n) ℂ :=
  Function.update Y 0 D

theorem withLead_zero (Y : Fin (m+1) → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    withLead Y D 0 = D := Function.update_self _ _ _

theorem withLead_same (Y : Fin (m+1) → Matrix (Fin n) (Fin n) ℂ) :
    withLead Y (Y 0) = Y := Function.update_eq_self _ _

theorem withLead_continuous (Y : Fin (m+1) → Matrix (Fin n) (Fin n) ℂ) :
    Continuous (withLead Y) := by
  apply continuous_pi
  intro j
  by_cases hj : j=0
  · subst j
    simp only [withLead_zero]
    exact continuous_id
  · simp only [withLead, Function.update_of_ne hj]
    exact continuous_const

theorem finish_normalization (P : PreparedPencil d) : Nonempty (NormalizedPencil d) := by
  classical
  let R : (Fin (P.m+1) → Matrix (Fin d) (Fin d) ℂ) → Matrix (PairDim d) (PairDim d) ℂ :=
    assembledDensity P.a
  have hR : Continuous R := assembledDensity_continuous _
  obtain ⟨Oa,hoa,ha₀,ha⟩ := posDef_open_family R hR (assembledDensity_hermitian _) P.Y P.pos
  obtain ⟨Ob,hob,hb₀,hb⟩ := posDef_open_family (fun Y => partialTranspose (R Y))
    (partialTranspose_continuous.comp hR)
    (fun Y => partialTranspose_hermitian (assembledDensity_hermitian _ Y)) P.Y P.posPT
  obtain ⟨Oc,hoc,hc₀,hc⟩ := open_diskTest P.Y P.cut
  let O : Set (Matrix (Fin d) (Fin d) ℂ) := (withLead P.Y)⁻¹' (Oa ∩ (Ob ∩ Oc))
  have ho : IsOpen O := by
    change IsOpen ((withLead P.Y) ⁻¹' (Oa ∩ (Ob ∩ Oc)))
    exact (hoa.inter (hob.inter hoc)).preimage (withLead_continuous P.Y)
  have ho₀ : P.Y 0 ∈ O := by
    change withLead P.Y (P.Y 0) ∈ Oa ∩ (Ob ∩ Oc)
    rw [withLead_same]
    exact ⟨ha₀,hb₀,hc₀⟩
  obtain ⟨D,hDO,hD⟩ := simple_within_open (P.Y 0) ho ho₀
  let Y := withLead P.Y D
  have hY₀ : Y 0 = D := withLead_zero _ _
  have hY : Y ∈ Oa ∩ (Ob ∩ Oc) := hDO
  obtain ⟨V,W,z,hVW,hWV,hDiag,hEig,_,hTr,hSq⟩ := diagonalize_simple D hD
  obtain ⟨u,hu,hphi,hr⟩ := phase_exists (PPT.Inertia.traceSq D)
  have hunit : Complex.normSq u = 1 := by
    rw [square_complex] at hu
    exact_mod_cast hu
  let e : Fin (P.m+1) → ℂ := fun i => if i=0 then u else 1
  let a' : Fin (P.m+1) → ℂ := fun i => star (e i) * P.a i
  let Y' : Fin (P.m+1) → Matrix (Fin d) (Fin d) ℂ := fun i => e i • Y i
  have he (i : Fin (P.m+1)) : Complex.normSq (e i) = 1 := by
    by_cases h : i=0 <;> simp [e,h,hunit]
  have hWeight (i : Fin (P.m+1)) : PPT.Inertia.weight complexCoordinates.toReadout a' i =
      Complex.normSq (P.a i) := by
    change complexCoordinates.re (PPT.Trace.sq (star (e i)*P.a i)) = _
    rw [normalized_weight_is, phase_preserves_weight (he i)]
  have hphys : assembledDensity a' Y' = assembledDensity P.a Y := rephase_density _ _ _ he
  have hPpt : PPT.IsPPT (assembledDensity a' Y') := by
    rw [hphys]
    exact (ppt_iff_posSemidef _).mpr ⟨(ha Y hY.1).posSemidef, (hb Y hY.2.1).posSemidef⟩
  have hD₁ : Y' 0 = u • D := by
    change e 0 • Y 0 = u • D
    rw [hY₀, show e 0 = u by simp [e]]
  refine ⟨{
    m := P.m, a := a', Y := Y', ppt := hPpt, disk := rephase_disk e Y he (hc Y hY.2.2)
    maxWeight := ?_, weight_one := ?_, V := V, W := W, z := fun i => u*z i,
    invertibleV := hVW, invertibleW := hWV, conjugate := ?_, eigen := ?_,
    trace := ?_, traceSq := ?_, phase := ?_, real := ?_ }⟩
  · intro i
    rw [hWeight,hWeight]
    exact P.maxWeight i
  · rw [real_total_fin]
    simpa only [hWeight] using P.weight_one
  · rw [hD₁]
    exact smul_diagonalization u hDiag
  · intro i
    rw [hD₁]
    exact eigenvalue_smul u (hEig i)
  · rw [hD₁]
    exact trace_spectrum_smul u hTr
  · rw [hD₁]
    exact traceSq_spectrum_smul u hSq
  · change (PPT.Inertia.traceSq (Y' 0)).im = 0
    rwa [hD₁, traceSq_smul]
  · change 0 ≤ (PPT.Inertia.traceSq (Y' 0)).re
    rwa [hD₁, traceSq_smul]

theorem normalize_traceOne_counterexample (hd : 1 ≤ n)
    (ρ : Matrix (PairDim (n+1)) (PairDim (n+1)) ℂ) (hρ : ρ.PosSemidef)
    (hΓ : (partialTranspose ρ).PosSemidef) (ht : ρ.trace.re = 1)
    (hno : ¬ SchmidtNumberLE n ρ) : Nonempty (NormalizedPencil (n+1)) := by
  obtain ⟨W,hW,htrace,hpos⟩ := projective_witness ρ hρ.isHermitian ht hno
  obtain ⟨R,hR,hRΓ,hRtrace⟩ := witness_strictify hρ hΓ htrace
  obtain ⟨P⟩ := prepare_pencil hd hR hRΓ hW hRtrace hpos
  exact finish_normalization P

end
end PPT.Concrete


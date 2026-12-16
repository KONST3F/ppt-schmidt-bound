import PPT.PencilBound

/-!
# Trace moments by rectangular deflation

Suppose that every nonempty square matrix over the given field has an
eigenvalue. If λ is one for A of size n+1, the kernel elimination gives
A − λ I = L R with inner dimension n. Passing to D = R L + λ I drops
one coordinate. Cyclicity of rectangular trace gives the two moment
identities; an eigenvalue of D either equals λ or lifts along L.
Neither a diagonalization nor a determinant identity is assumed.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {I : Type} {n m : Nat}

def EigenvalueExists (K : Type) [Field K] : Prop :=
  ∀ n : Nat, ∀ A : Matrix (n+1) K, ∃ z, HasEigenvalue A z

def translated (A : Matrix n K) (z : K) := add A (smul z (eye n K))

theorem factor_shift {A : Matrix (n+1) K} {z : K} (hz : HasEigenvalue A z) :
    ∃ (L : Fin (n+1) → Fin n → K) (R : Fin n → Fin (n+1) → K),
      A = translated (mul (Frame.fin n) L R) z := by
  obtain ⟨v,nz,hv⟩ := eigen_kernel _ hz
  obtain ⟨X,Y,H⟩ := kernel_rank _ v nz hv
  refine ⟨fun i j => X j i,Y,?_⟩
  funext i j
  have t := H i j
  change A i j - (if i=j then 1 else 0)*z = sigma (fun k => X k i * Y k j) at t
  rw [sigma_total] at t
  change A i j = total (List.finRange n) (fun k => X k i * Y k j) +
    z * (if i=j then 1 else 0)
  grind

theorem translated_trace (A : Matrix n K) (z : K) :
    tr (Frame.fin n) (translated A z) = tr (Frame.fin n) A + z*(n:K) := by
  rw [translated,tr_add,tr_smul,tr_eye]

theorem translated_square (A : Matrix n K) (z : K) :
    tr (Frame.fin n) (mul (Frame.fin n) (translated A z) (translated A z)) =
      tr (Frame.fin n) (mul (Frame.fin n) A A) +
        2*z*tr (Frame.fin n) A + z*z*(n:K) := by
  unfold translated
  rw [add_mul,mul_add,mul_add,mul_smul,smul_mul,smul_mul,mul_smul,eye_left,eye_left,eye_right]
  simp only [tr_add,tr_smul,tr_eye]
  grind

theorem rectangular_moment (G : Frame I) (F : Frame (Fin n)) (L : I → Fin n → K)
    (R : Fin n → I → K) :
    tr G (mul G (mul F L R) (mul F L R)) = tr F (mul F (mul G R L) (mul G R L)) := by
  rw [mul_assoc_rect,tr_cycle_rect]
  simp only [mul_assoc_rect]

theorem drop_moments (L : Fin (n+1) → Fin n → K) (R : Fin n → Fin (n+1) → K) (z : K) :
    let A := translated (mul (Frame.fin n) L R) z
    let D := translated (mul (Frame.fin (n+1)) R L) z
    tr (Frame.fin (n+1)) A = z + tr (Frame.fin n) D ∧
    tr (Frame.fin (n+1)) (mul (Frame.fin (n+1)) A A) =
      z*z + tr (Frame.fin n) (mul (Frame.fin n) D D) := by
  dsimp only
  rw [translated_trace,translated_trace,translated_square,translated_square,
    rectangular_moment,tr_cycle_rect (Frame.fin (n+1)) (Frame.fin n) L R,Semiring.natCast_succ]
  grind

theorem translated_action (A : Matrix n K) (z : K) (v : Fin n → K) (i : Fin n) :
    columns (translated A z) v i = columns A v i + z * v i := by
  unfold translated add
  rw [columns_add]
  have e : columns (smul z (eye n K)) v i = z * v i := by
    unfold columns smul eye
    simp only [Semiring.mul_assoc,sigma_left]
    rw [sigma_delta i v]
  rw [e]

theorem columns_shift {L : Fin m → Fin n → K} {R : Fin n → Fin m → K}
    {v : Fin n → K} {z u : K}
    (h : ∀ i, columns (translated (mul (Frame.fin m) R L) z) v i = u * v i) :
    ∀ i, columns R (columns L v) i = (u-z)*v i := by
  intro i
  have q := h i
  rw [translated_action,columns_mul] at q
  change total (List.finRange m) (fun j => R i j * columns L v j) + z * v i = u * v i at q
  unfold columns
  rw [sigma_total]
  unfold columns at q
  grind

theorem lift_eigenvalue (L : Fin m → Fin n → K) (R : Fin n → Fin m → K)
    {z u : K} (hz : HasEigenvalue (translated (mul (Frame.fin n) L R) z) z)
    (hu : HasEigenvalue (translated (mul (Frame.fin m) R L) z) u) :
    HasEigenvalue (translated (mul (Frame.fin n) L R) z) u := by
  by_cases e : u = z
  · exact e.symm ▸ hz
  obtain ⟨v,⟨j,hj⟩,hv⟩ := hu
  have h := columns_shift (L := L) (R := R) (z := z) (u := u) (v := v) hv
  refine ⟨columns L v,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have q : ∀ i, columns L v i = 0 := by
      intro i
      exact Classical.byContradiction (fun h => hn ⟨i,h⟩)
    have t := h j
    have w : columns R (columns L v) j = 0 := by
      change sigma (fun i => R j i * columns L v i) = 0
      simp only [q,Semiring.mul_zero,sigma_zero]
    grind
  · intro i
    change columns _ (columns L v) i = _
    rw [translated_action,columns_mul]
    change total (List.finRange n) (fun j => L i j * columns R (columns L v) j) +
      z * columns L v i = _
    rw [← sigma_total]
    have t : sigma (fun j => L i j * columns R (columns L v) j) =
        (u-z) * columns L v i := by
      unfold columns
      rw [← sigma_left]
      apply congrArg sigma
      funext j
      have q := h j
      unfold columns at q
      grind
    rw [t]
    grind

/-- A list of eigenvalues accounting for both trace moments.
No claim about uniqueness of the list is needed. -/
theorem spectral_moments (alg : EigenvalueExists K) (A : Matrix n K) :
    ∃ z : Fin n → K, (∀ i, HasEigenvalue A (z i)) ∧
      tr (Frame.fin n) A = sigma z ∧
      tr (Frame.fin n) (mul (Frame.fin n) A A) = sigma (fun i => z i * z i) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨z₀,hz₀⟩ := alg n A
    obtain ⟨L,R,hA⟩ := factor_shift hz₀
    subst A
    obtain ⟨z,hz,ht,hs⟩ := ih (translated (mul (Frame.fin (n+1)) R L) z₀)
    obtain ⟨h₁,h₂⟩ := drop_moments L R z₀
    refine ⟨Fin.cases z₀ z,?_,?_,?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hz₀
      | succ j => exact lift_eigenvalue L R hz₀ (hz j)
    · rw [h₁,ht]
      rfl
    · rw [h₂,hs]
      rfl

end PPT.Inertia


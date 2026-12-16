import PPT.Trace

/-!
# Nonzero right kernels and separating pencils

We construct a rank decomposition by eliminating a column at the first
nonzero coordinate of a right kernel vector.  The eigenvalue test for
the pencil then follows from the sign of a separating form in normalized
coordinates.  Existence and diagonalization of that form are not assumed as
facts about all systems: they are explicit inputs to the last result.
-/

namespace PPT.Singular
open Lean.Grind PPT.Trace
variable {K : Type} [Field K]
variable {A I : Type} {n : Nat}

theorem sigma_scale (c : K) (f : Fin n → K) :
    sigma (fun i => f i * c) = sigma f * c := by
  induction n with
  | zero => change 0 = 0 * c; grind
  | succ n ih =>
    rw [sigma,sigma,ih (fun i => f i.succ)]
    grind

theorem sigma_add (f g : Fin n → K) :
    sigma (fun i => f i + g i) = sigma f + sigma g := by
  induction n with
  | zero => change 0 = (0:K) + 0; grind
  | succ n ih =>
    simp only [sigma]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem sigma_extract (i : Fin n) (x : Fin n → K) :
    sigma (fun j => x j * (if i=j then 1 else 0)) = x i := by
  simp only [CommRing.mul_comm (x _)]
  exact sigma_delta i x

theorem pivot_rank (M : A → Fin (n+1) → K) (v : Fin (n+1) → K)
    (h₀ : v 0 ≠ 0) (h : ∀ i, sigma (fun j => M i j * v j) = 0) :
    RankLE n (fun p : A × Fin (n+1) => M p.1 p.2) := by
  let L : Fin n → A → K := fun t i => M i t.succ
  let R : Fin n → Fin (n+1) → K :=
    fun t => Fin.cases (-(v t.succ) / v 0) (fun j => if j=t then 1 else 0)
  refine ⟨L,R,?_⟩
  intro i j
  induction j using Fin.cases with
  | zero =>
    change M i 0 = sigma (fun t : Fin n => M i t.succ * (-(v t.succ) / v 0))
    have h' := h i
    rw [sigma] at h'
    have hmult : sigma (fun t : Fin n => M i t.succ * (-(v t.succ) / v 0)) =
        sigma (fun t : Fin n => M i t.succ * v t.succ) * (-(1:K) / v 0) := by
      rw [← sigma_scale]
      apply congrArg sigma
      funext t
      grind
    rw [hmult]
    grind
  | succ j => exact (sigma_extract j (fun u => M i u.succ)).symm

theorem add_column (M : A → Fin (n+1) → K) {r : Nat}
    (h : RankLE r (fun p : A × Fin n => M p.1 p.2.succ)) :
    RankLE (r+1) (fun p : A × Fin (n+1) => M p.1 p.2) := by
  obtain ⟨a,b,hab⟩ := h
  let L : Fin (r+1) → A → K := Fin.cases (fun i => M i 0) a
  let R : Fin (r+1) → Fin (n+1) → K :=
    Fin.cases (Fin.cases 1 (fun _ => 0)) (fun t => Fin.cases 0 (b t))
  refine ⟨L,R,?_⟩
  intro i j
  rw [sigma]
  induction j using Fin.cases with
  | zero =>
    change M i 0 = M i 0 * 1 + sigma (fun t => a t i * 0)
    simp only [Semiring.mul_zero,sigma_zero,Semiring.mul_one, Semiring.add_zero]
  | succ j =>
    change M i j.succ = M i 0 * 0 + sigma (fun t => a t i * b t j)
    change ∀ i j, M i j.succ = sigma (fun t => a t i * b t j) at hab
    rw [hab]
    grind

/-- An explicit factorization with one fewer product vector. -/
theorem kernel_rank (M : A → Fin (n+1) → K) (v : Fin (n+1) → K)
    (nz : ∃ i, v i ≠ 0) (h : ∀ i, sigma (fun j => M i j * v j) = 0) :
    RankLE n (fun p : A × Fin (n+1) => M p.1 p.2) := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := nz
    have e : i = 0 := by omega
    exact pivot_rank M v (e ▸ hi) h
  | succ n ih =>
    by_cases h₀ : v 0 = 0
    · have nv : ∃ i : Fin (n+1), v i.succ ≠ 0 := by
        obtain ⟨i,hi⟩ := nz
        induction i using Fin.cases with
        | zero => exact False.elim (hi h₀)
        | succ i => exact ⟨i,hi⟩
      apply add_column
      apply ih (fun i j => M i j.succ) (fun j => v j.succ) nv
      intro i
      have h' := h i
      rw [sigma,h₀] at h'
      grind
    · exact pivot_rank M v h₀ h

def shifted (M : Mat (Fin n) K) (e : K) : Mat (Fin n) K :=
  fun i j => M i j - (if i=j then 1 else 0) * e

def HasEigenvalue (M : Mat (Fin n) K) (e : K) : Prop :=
  ∃ (v : Fin n → K), (∃ i, v i ≠ 0) ∧ ∀ i, sigma (fun j => M i j * v j) = e * v i

theorem eigen_kernel (M : Mat (Fin n) K) {e : K} (h : HasEigenvalue M e) :
    ∃ (v : Fin n → K), (∃ i, v i ≠ 0) ∧ ∀ i, sigma (fun j => shifted M e i j * v j) = 0 := by
  obtain ⟨v,nz,hv⟩ := h
  refine ⟨v,nz,?_⟩
  intro i
  have eq : (fun j => shifted M e i j * v j) =
      fun j => M i j * v j + (if i=j then (1:K) else 0) * (v j * (-e)) := by
    funext j
    unfold shifted
    grind
  rw [eq,sigma_add,hv,sigma_delta i (fun j => v j * (-e))]
  grind

/-- A singularity persists under multiplication by the original leading
matrix, with no hypothesis about an inverse for that matrix. -/
theorem filtered_rank (M : Mat (Fin (n+1)) K) {e : K} (h : HasEigenvalue M e)
    (A₀ : Mat (Fin (n+1)) K) :
    RankLE n (fun p : Fin (n+1) × Fin (n+1) =>
      mul (Frame.fin (n+1)) A₀ (shifted M e) p.1 p.2) := by
  obtain ⟨v,nz,hv⟩ := eigen_kernel M h
  let X := fun p : Fin (n+1) × Fin (n+1) => fun _ : Unit => shifted M e p.1 p.2
  exact mix_rank (Frame.fin (n+1)) A₀ X ()
    (kernel_rank (shifted M e) v nz hv)

variable [Hermitian K]

def combination (s : List I) (Y : I → Mat A K) (w : I → K) : Mat A K :=
  terms s (fun i a b => w i * Y i a b)

def test (s : List I) (Y : I → Mat (Fin n) K) (A₀ : Mat (Fin n) K) (w : I → K) (e : K) :=
  mul (Frame.fin n) A₀ (shifted (combination s Y w) e)

/-- Equation (1) at every eigenvalue, given the normalized separating
form. The cone notation is the scalar-field version of 0 ≤ Σ|wᵢ|² − |e|². -/
theorem spectral_test (s : List I) (Y : I → Mat (Fin (n+1)) K) (A₀ : Mat (Fin (n+1)) K)
    (W : Mat (Fin (n+1)) K → K)
    (sign : ∀ Z, RankLE n (fun p => Z p.1 p.2) → Hermitian.cone (W Z))
    (diagonal : ∀ w e, W (test s Y A₀ w e) = total s (fun i => sq (w i)) - sq e)
    (w : I → K) {e : K} (hev : HasEigenvalue (combination s Y w) e) :
    Hermitian.cone (total s (fun i => sq (w i)) - sq e) := by
  rw [← diagonal]
  exact sign _ (filtered_rank _ hev _)

end PPT.Singular

import PPT.Singular

/-!
# Reduction of the one-negative-direction test

Gaussian elimination proves the square-matrix dichotomy needed in the
separating-form argument. We take existence of an eigenvalue over the
coefficient field as an explicit input. No determinant library is required.
-/

namespace PPT.Singular
open Lean.Grind PPT.Trace

variable {K : Type} [Field K] {n : Nat}

theorem sigma_left (c : K) (f : Fin n → K) :
    sigma (fun i => c * f i) = c * sigma f := by
  simp only [CommRing.mul_comm c, sigma_scale]

theorem sigma_sub (f g : Fin n → K) :
    sigma (fun i => f i - g i) = sigma f - sigma g := by
  induction n with
  | zero => change 0 = (0:K) - 0; grind
  | succ n ih =>
    simp only [sigma]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem sigma_total (f : Fin n → K) : sigma f = total (List.finRange n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sigma,List.finRange_succ]
    change f 0 + sigma (fun i => f i.succ) =
      f 0 + total ((List.finRange n).map Fin.succ) f
    rw [total_map,ih]

abbrev Matrix (n : Nat) (K : Type) := Mat (Fin n) K

def times (X : Matrix n K) (v : Fin n → K) (i : Fin n) :=
  sigma (fun j => X i j * v j)

def Null (X : Matrix n K) : Prop :=
  ∃ (v : Fin n → K), (∃ i, v i ≠ 0) ∧ ∀ i, times X v i = 0

def Onto (X : Matrix n K) : Prop :=
  ∀ y : Fin n → K, ∃ v, ∀ i, times X v i = y i

def reduced (X : Matrix (n+1) K) : Matrix n K :=
  fun i j => X i.succ j.succ - (X i.succ 0 / X 0 0) * X 0 j.succ

def extend (X : Matrix (n+1) K) (t : K) (v : Fin n → K) : Fin (n+1) → K :=
  Fin.cases ((t - sigma (fun j => X 0 j.succ * v j)) / X 0 0) v

theorem extend_zero (X : Matrix (n+1) K) (h : X 0 0 ≠ 0) (t : K) (v : Fin n → K) :
    times X (extend X t v) 0 = t := by
  unfold times
  rw [sigma]
  change X 0 0 * ((t - sigma (fun j => X 0 j.succ * v j)) / X 0 0) +
    sigma (fun j => X 0 j.succ * v j) = t
  grind

theorem extend_succ (X : Matrix (n+1) K) (t : K) (v : Fin n → K) (i : Fin n) :
    times X (extend X t v) i.succ =
      (X i.succ 0 / X 0 0) * t + times (reduced X) v i := by
  unfold times reduced
  rw [sigma]
  change X i.succ 0 * ((t - sigma (fun j => X 0 j.succ * v j)) / X 0 0) +
    sigma (fun j => X i.succ j.succ * v j) = _
  have f : (fun j => (X i.succ j.succ - X i.succ 0 / X 0 0 * X 0 j.succ) * v j) =
      fun j => X i.succ j.succ * v j - X i.succ 0 / X 0 0 * (X 0 j.succ * v j) := by
    funext j
    grind
  rw [f,sigma_sub,sigma_left]
  grind

theorem nonzero_pivot (X : Matrix (n+1) K) (hp : X 0 0 ≠ 0)
    (ih : Null (reduced X) ∨ Onto (reduced X)) : Null X ∨ Onto X := by
  rcases ih with ⟨v,⟨j,hj⟩,hv⟩ | ho
  · left
    refine ⟨extend X 0 v,⟨j.succ,hj⟩,?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact extend_zero X hp 0 v
    | succ i => rw [extend_succ,hv]; grind
  · right
    intro y
    obtain ⟨v,hv⟩ := ho (fun i => y i.succ - X i.succ 0 / X 0 0 * y 0)
    refine ⟨extend X (y 0) v,?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact extend_zero X hp _ _
    | succ i => rw [extend_succ,hv]; grind

def reindex (p i : Fin (n+1)) := if i=0 then p else if i=p then 0 else i

theorem reindex_twice (p i : Fin (n+1)) : reindex p (reindex p i) = i := by
  unfold reindex
  grind

/-- Gaussian elimination with a row pivot. -/
theorem square_dichotomy (X : Matrix n K) : Null X ∨ Onto X := by
  induction n with
  | zero =>
    right
    intro y
    exact ⟨y,fun i => Fin.elim0 i⟩
  | succ n ih =>
    by_cases zero : ∀ i, X i 0 = 0
    · left
      refine ⟨Fin.cases 1 (fun _ => 0),⟨0,Ne.symm Field.zero_ne_one⟩,?_⟩
      intro i
      unfold times
      rw [sigma]
      change X i 0 * 1 + sigma (fun j : Fin n => X i j.succ * 0) = 0
      simp only [Semiring.mul_zero,sigma_zero,zero,Semiring.zero_mul,Semiring.add_zero]
    · obtain ⟨p,hp⟩ := Classical.not_forall.mp zero
      let Y := fun i => X (reindex p i)
      have pivot : Y 0 0 ≠ 0 := by simpa [Y,reindex] using hp
      have hY (x : Fin (n+1) → K) (i : Fin (n+1)) :
          times Y x (reindex p i) = times X x i := by
        simp only [Y,times,reindex_twice]
      rcases nonzero_pivot Y pivot (ih (reduced Y)) with ⟨v,hv,h⟩ | ho
      · exact .inl ⟨v,hv,fun i => (hY v i).symm.trans (h (reindex p i))⟩
      · right
        intro y
        obtain ⟨v,h⟩ := ho (fun i => y (reindex p i))
        refine ⟨v,?_⟩
        intro i
        rw [← hY,h,reindex_twice]

/-- Every square matrix of maximal rank admits a right division by
arbitrary target matrices. -/
theorem right_division (X Y : Matrix (n+1) K)
    (full : ¬RankLE n (fun p => X p.1 p.2)) :
    ∃ Z, mul (Frame.fin (n+1)) X Z = Y := by
  rcases square_dichotomy X with ⟨v,nz,hv⟩ | ho
  · exact False.elim (full (kernel_rank X v nz hv))
  · have hh (j : Fin (n+1)) := ho (fun i => Y i j)
    let Z := fun i j => Classical.choose (hh j) i
    refine ⟨Z,?_⟩
    funext i j
    have e := Classical.choose_spec (hh j) i
    unfold times at e
    rw [sigma_total] at e
    exact e

theorem mul_shifted (X Z : Matrix n K) (e : K) :
    mul (Frame.fin n) X (shifted Z e) =
      fun i j => mul (Frame.fin n) X Z i j - e * X i j := by
  funext i j
  change total (List.finRange n) (fun k => X i k * shifted Z e k j) =
    total (List.finRange n) (fun k => X i k * Z k j) - e * X i j
  rw [← sigma_total,← sigma_total]
  have h : (fun k => X i k * shifted Z e k j) =
      fun k => X i k * Z k j - e * (X i k * (if j=k then 1 else 0)) := by
    funext k
    unfold shifted
    by_cases h : k = j <;> grind
  rw [h,sigma_sub,sigma_left,sigma_extract j (X i)]

/-- A two-plane has a low-rank direction. The only spectral input is the
existence of eigenvalues in the coefficient field. -/
theorem singular_direction
    (eigen : ∀ Z : Matrix (n+1) K, ∃ e, HasEigenvalue Z e)
    (X Y : Matrix (n+1) K) :
    RankLE n (fun p => X p.1 p.2) ∨
    ∃ e, RankLE n (fun p => Y p.1 p.2 - e * X p.1 p.2) := by
  by_cases h : RankLE n (fun p => X p.1 p.2)
  · exact .inl h
  · obtain ⟨Z,hZ⟩ := right_division X Y h
    obtain ⟨e,he⟩ := eigen Z
    have r := filtered_rank Z he X
    rw [mul_shifted,hZ] at r
    exact .inr ⟨e,r⟩

variable [Hermitian K]

/-- Two independent directions cannot span a nonpositive plane for a
form strictly positive on all nonzero low-rank matrices. -/
theorem no_nonpositive_plane
    (eigen : ∀ Z : Matrix (n+1) K, ∃ e, HasEigenvalue Z e)
    (W : Matrix (n+1) K → K)
    (pos : ∀ Z, RankLE n (fun p => Z p.1 p.2) → Z ≠ (fun _ _ => 0) →
      Hermitian.cone (W Z) ∧ W Z ≠ 0)
    (X Y : Matrix (n+1) K) (hx : X ≠ (fun _ _ => 0))
    (indep : ∀ e, (fun i j => Y i j - e * X i j) ≠ (fun _ _ => 0))
    (hn : Hermitian.cone (-W X))
    (hn' : ∀ e, Hermitian.cone (-W (fun i j => Y i j - e * X i j))) : False := by
  rcases singular_direction eigen X Y with h | ⟨e,h⟩
  · obtain ⟨hp,hp'⟩ := pos X h hx
    exact hp' (Hermitian.pointed _ _ hp hn (by grind))
  · obtain ⟨hp,hp'⟩ := pos (fun i j => Y i j - e * X i j) h (indep e)
    exact hp' (Hermitian.pointed _ _ hp (hn' e) (by grind))

end PPT.Singular

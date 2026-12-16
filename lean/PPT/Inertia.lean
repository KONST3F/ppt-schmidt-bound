import PPT.Normalize

/-!
# Finite-dimensional inertia tools

A padded Gaussian elimination bounds the dimension of a family of columns
on which a specified list of linear functionals separates zero. The swap
and averaged-exchange calculations also use the sum over unordered pairs
and its exact length.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular

variable {K : Type} [Field K] {A I J : Type} {n m : Nat}

abbrev Pair (n : Nat) := Fin n × Fin n
def frame (n : Nat) := (Frame.fin n).prod (Frame.fin n)

/-- A family with more columns than listed rows has a dependent column.
Padding the list to a square with zero rows rules out the surjective case. -/
theorem wide_kernel (s : List A) {m : Nat} (h : s.length < m) (M : A → Fin m → K) :
    ∃ v : Fin m → K, (∃ i, v i ≠ 0) ∧ ∀ j ∈ s, sigma (fun k => M j k * v k) = 0 := by
  let L : Matrix m K := fun i k => if u : i.val < s.length then M s[i.val] k else 0
  rcases square_dichotomy L with ⟨v,nz,hv⟩ | ho
  · refine ⟨v,nz,?_⟩
    intro j hj
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem hj
    have e := hv ⟨t,by omega⟩
    simpa only [times,L,dite_eq_left ht] using e
  · obtain ⟨w,hw⟩ := ho (fun _ => 1)
    have e := hw ⟨s.length,h⟩
    simp only [times,L,Nat.lt_irrefl,dite_eq_right,not_false_eq_true,
      Semiring.zero_mul,sigma_zero] at e
    exact False.elim (Field.zero_ne_one e)

def pairs : (n : Nat) → List (Pair n)
  | 0 => []
  | n+1 => (List.finRange n).map (fun i => (0,i.succ)) ++
      (pairs n).map (fun i => (i.1.succ,i.2.succ))

theorem lengths (n : Nat) :
    2*(pairs n).length+n = n*n ∧ 2*(n+(pairs n).length) = n*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [pairs,List.length_append,List.length_map,List.length_finRange]
    have h : (n+1)*(n+1) = n*n+n+n+1 := by grind
    have g : (n+1)*(n+1+1) = n*n+n+n+n+2 := by grind
    omega

theorem pair_lengths (n : Nat) :
    2*(pairs n).length = n*(n-1) ∧ 2*(n+(pairs n).length) = n*(n+1) := by
  have h := lengths n
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem total_sub (s : List I) (f g : I → K) :
    total s (fun i => f i - g i) = total s f - total s g := by
  induction s with
  | nil => change 0 = (0:K) - 0; grind
  | cons i s ih =>
    change f i - g i + total s (fun i => f i - g i) = f i + total s f - (g i + total s g)
    grind

theorem split_sum (f : Pair n → K) :
    total (frame n).items f =
      total (List.finRange n) (fun i => f (i,i)) +
      total (pairs n) (fun i => f i + f i.swap) := by
  induction n with
  | zero => change (0:K) = 0+0; grind
  | succ n ih =>
    have h := ih (fun i => f (i.1.succ,i.2.succ))
    unfold frame at h ⊢
    rw [total_prod] at h ⊢
    simp only [Frame.fin] at h ⊢
    rw [List.finRange_succ,pairs,total_append,total_map,total_map]
    simp only [Prod.fst_swap,Prod.snd_swap] at h
    change ((f (0,0) + total ((List.finRange n).map Fin.succ) (fun j => f (0,j))) +
      total ((List.finRange n).map Fin.succ)
        (fun i => f (i,0) + total ((List.finRange n).map Fin.succ) (fun j => f (i,j)))) =
      f (0,0) + total ((List.finRange n).map Fin.succ) (fun i => f (i,i)) +
        (total (List.finRange n) (fun i => f (0,i.succ)+f (i.succ,0)) +
         total (pairs n) (fun i => f (i.1.succ,i.2.succ)+f (i.2.succ,i.1.succ)))
    simp only [total_map,total_add] at h ⊢
    grind

/-- A rank bound from a list of linear tests separating the zero vector. -/
theorem projection_bound (s : List A) (M : A → Fin m → K)
    (test : ∀ v : Fin m → K, (∃ i, v i ≠ 0) →
      (∀ j ∈ s, sigma (fun k => M j k * v k) = 0) → False) :
    m ≤ s.length := by
  by_cases h : s.length < m
  · obtain ⟨v,nz,hv⟩ := wide_kernel s h M
    exact False.elim (test v nz hv)
  · omega

/-- Linear combination of the columns of a possibly rectangular matrix. -/
def columns (B : I → Fin m → K) (v : Fin m → K) (i : I) :=
  sigma (fun j => B i j * v j)

theorem columns_add (X Y : I → Fin m → K) (v : Fin m → K) (i : I) :
    columns (fun i j => X i j + Y i j) v i = columns X v i + columns Y v i := by
  unfold columns
  rw [← sigma_add]
  apply congrArg sigma
  funext k
  grind

theorem columns_sub (X Y : I → Fin m → K) (v : Fin m → K) (i : I) :
    columns (fun i j => X i j - Y i j) v i = columns X v i - columns Y v i := by
  unfold columns
  rw [← sigma_sub]
  apply congrArg sigma
  funext k
  grind

theorem columns_mul (F : Frame I) (B : J → I → K) (X : I → Fin m → K)
    (v : Fin m → K) (i : J) :
    columns (mul F B X) v i = total F.items (fun j => B i j * columns X v j) := by
  unfold columns
  simp only [sigma_total]
  exact congrFun (congrFun (mul_assoc_rect (Frame.fin m) F B X
    (fun j (_ : Unit) => v j)) i) ()

end PPT.Inertia


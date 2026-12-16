import PPT.Witness

/-!
# The unnormalized example has no Schmidt-number-two decomposition

Given any Gram factor of R, we recover its seven coefficient rows. A
linear relation between rows of R holds between rows of the factor:
the difference is in their span and orthogonal to them. Each column
therefore belongs to the range of V. We sum the nonnegative values
of 2500 Q and compute that sum from the Gram entries. The result is
-5425, which cannot belong to a pointed cone containing all norms.

The proof concerns the explicit unnormalized matrix. It does not use a
complex-number realization, a positivity criterion for matrices, or a
general upper bound on the Schmidt number.
-/

namespace PPT.Example
open Lean.Grind
variable {K : Type} [Field K] [Hermitian K]
variable {I : Type}

/-- Express the sum of the scaled forms by Gram entries. -/
private def moment (s : List I) (h : Nat → I → K) :=
  let m := fun a b => ip s (h a) (h b)
  2500 * m 0 0 + 500 * (m 0 4 + m 4 0) + 100 * m 4 4 +
  2500 * m 2 2 - 4999 * m 1 1 - 500 * (m 1 5 + m 5 1)

private theorem add_row (s : List I) (h : Nat → I → K) (j : I) :
    moment (j::s) h = scaled (h 0 j) (h 1 j) (h 2 j) (h 4 j) (h 5 j) + moment s h := by
  have b : bar (5:K) = 5 := by
    have hh : (5:K) = 1+1+1+1+1 := by grind
    rw [hh]
    simp only [Hermitian.bar_add, Hermitian.bar_one]
  unfold moment scaled sq
  simp only [ip, List.foldr_cons,Hermitian.bar_add,Hermitian.bar_mul,b]
  grind

private theorem sum_bound (s : List I) (h : Nat → I → K)
    (e : K) (he : 1000*e = 1) (be : bar e = e)
    (hr : ∀ t, RankLE 2 (perturbed (fun i => h i t) e)) :
    Hermitian.cone (moment s h) := by
  induction s with
  | nil =>
    have hz : moment [] h = 0 := by
      unfold moment
      simp only [ip,List.foldr_nil]
      grind
    rw [hz]
    exact Hermitian.cone_zero
  | cons j s ih =>
    rw [add_row]
    exact Hermitian.cone_add _ _ (witness_nonnegative (fun i => h i j) e he be (hr j)) ih

attribute [local instance] Semiring.natCast
private theorem scaleCon (u : K) (h : Hermitian.cone u) (n : Nat) :
    Hermitian.cone ((n:K) * u) := by
  induction n with
  | zero =>
    rw [show (↑(0:Nat):K)*u = 0 by grind]
    exact Hermitian.cone_zero
  | succ n ih =>
    rw [show (↑(n+1):K)*u = (n:K)*u + u by grind]
    exact Hermitian.cone_add _ _ ih h

private theorem contradiction (w : Hermitian.cone (-5425 : K)) : False := by
  have h1 : Hermitian.cone (1:K) := by
    have h := Hermitian.cone_norm (1:K)
    rw [Hermitian.bar_one, Semiring.one_mul] at h
    exact h
  have hn := Hermitian.cone_add _ _ w (scaleCon 1 h1 5424)
  have abs := Hermitian.pointed _ _ h1 hn (by grind)
  grind

abbrev Pair := Fin 4 × Fin 4

/-- The rational example's real coefficient matrix T in the scalar field. -/
def coefficient (n m : Nat) : K :=
  match n, m with
  | 0, 0 => 78
  | 1, 1 => 75
  | 2, 2 => 78
  | 3, 3 => 100
  | 4, 4 => 225
  | 5, 5 => 10000
  | 6, 6 => 3000000
  | 0, 4 | 4, 0 => 6
  | 1, 5 | 5, 1 => 49
  | 2, 6 | 6, 2 => 185
  | _, _ => 0

/-- Apply the Hankel perturbation in both indices of T; this is V T Vᵀ. -/
def unnormalized (e : K) : State (Fin 4) (Fin 4) K :=
  fun i j => perturbed (fun a => perturbed (coefficient a) e j) e i

/-- Select a representative of each antidiagonal; the representative
for index five needs a correction. -/
private def pick : Nat → Pair
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | 3 => (0,3)
  | 4 => (1,3)
  | 5 => (2,3)
  | _ => (3,3)

private def addr (i : Pair) : Nat := i.1.val + i.2.val

private theorem pick_addr : ∀ i : Pair, addr (pick (addr i)) = addr i := by
  rintro ⟨i,j⟩
  revert i j
  decide +kernel

private def twist (e : K) (i : Pair) :=
  if i.1=2 ∧ i.2=3 then e else if i.1=3 ∧ i.2=2 then -e else 0

omit [Hermitian K] in
private theorem row (h : Nat → K) (e : K) (i : Pair) :
    perturbed h e i = h (addr i) + twist e i * h 1 := by
  unfold perturbed twist addr
  split <;> first | grind | split <;> grind

omit [Hermitian K] in
private theorem row_relation (e : K) (i j : Pair) :
    unnormalized e i j - (twist e i - twist e (pick (addr i))) * unnormalized e (0,1) j =
      unnormalized e (pick (addr i)) j := by
  unfold unnormalized
  rw [row _ _ i, row _ _ (pick _), pick_addr]
  change _ - _ * (perturbed (coefficient 1) e j + 0) = _
  grind

/-- If x - c z - y is orthogonal to x, y and z, it vanishes. -/
private theorem orthogonal (F : Frame I) (x y z : I → K) (c : K)
    (hx : ip F.items x x - c * ip F.items z x = ip F.items y x)
    (hy : ip F.items x y - c * ip F.items z y = ip F.items y y)
    (hz : ip F.items x z - c * ip F.items z z = ip F.items y z) :
    ∀ t, x t - c*z t = y t := by
  let d := fun j => x j - c*z j
  let w := fun j => d j - (1:K)*y j
  have wx : ip F.items w x = 0 := by
    unfold w d
    rw [ip_diff,ip_diff,hx]
    grind
  have wy : ip F.items w y = 0 := by
    unfold w d
    rw [ip_diff,ip_diff,hy]
    grind
  have wz : ip F.items w z = 0 := by
    unfold w d
    rw [ip_diff,ip_diff,hz]
    grind
  have ww : ip F.items w w = 0 := by
    rw [ip_diff_right _ d y w 1,ip_diff_right _ x z w c, wx,wy,wz]
    grind
  intro t
  have h := congrFun (ip_definite F w ww) t
  change x t - c*z t - 1*y t = 0 at h
  grind

private def coeffs (e : K) (x : Pair → I → K) (n : Nat) (t : I) :=
   x (pick n) t - twist e (pick n) * x (0,1) t

private theorem factor (e : K) (F : Frame I) (x : Pair → I → K)
    (hg : ∀ i j, ip F.items (x i) (x j) = unnormalized e i j)
    (t : I) : (fun i => x i t) = perturbed (fun n => coeffs e x n t) e := by
  funext i
  have h (j : Pair) : ip F.items (x i) (x j) -
       (twist e i - twist e (pick (addr i))) * ip F.items (x (0,1)) (x j)
       = ip F.items (x (pick (addr i))) (x j) := by
    rw [hg,hg,hg]
    exact row_relation e i j
  have H := orthogonal F (x i) (x (pick (addr i))) (x (0,1))
    (twist e i - twist e (pick (addr i))) (h i) (h _) (h _) t
  rw [row]
  unfold coeffs
  change x i t = x (pick (addr i)) t - twist e (pick (addr i))* x (0,1) t +
    twist e i*(x (0,1) t - 0*x (0,1) t)
  grind

private theorem moment_exact (e : K) (be : bar e = e) (F : Frame I) (x : Pair → I → K)
    (hg : ∀ i j, ip F.items (x i) (x j) = unnormalized e i j) :
    moment F.items (coeffs e x) = -5425 := by
  have hp (i j : Nat) :
      ip F.items (coeffs e x i) (coeffs e x j) =
       unnormalized e (pick i) (pick j) - twist e (pick i) * unnormalized e (0,1) (pick j) -
      bar (twist e (pick j)) *
       (unnormalized e (pick i) (0,1) - twist e (pick i) * unnormalized e (0,1) (0,1)) := by
    unfold coeffs
    rw [ip_diff_right,ip_diff,ip_diff,hg,hg,hg,hg]
  unfold moment
  simp only [hp]
  simp [unnormalized, perturbed,coefficient,pick,twist,be]
  grind

/-- For ε = 1/1000 the unnormalized matrix admits no finite
ensemble whose vectors all have Schmidt rank at most two. -/
theorem no_low_rank_ensemble (e : K) (he : 1000*e=1) (be : bar e = e) :
    ¬SchmidtLE 2 (unnormalized e) := by
  rintro ⟨I,F,x,hg,hr⟩
  have low (t : I) : RankLE 2 (perturbed (fun n => coeffs e x n t) e) := by
    rw [← factor e F x hg t]
    exact hr t
  have nonneg := sum_bound F.items (coeffs e x) e he be low
  rw [moment_exact e be F x hg] at nonneg
  exact contradiction nonneg

end PPT.Example

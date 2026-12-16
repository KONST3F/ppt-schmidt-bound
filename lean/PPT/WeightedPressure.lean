import PPT.PencilBound
import PPT.Bridge.ResolventForm

/-!
# Weighted-exchange trace pressure without spectral hypotheses

The same projection argument as for the unweighted swap applies to
weighted exchanges with a bipartition of the coordinate labels.
One row is needed for each diagonal index and each unordered pair
on the same side. The estimate holds after any rectangular congruence.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace
open PPT.Singular (sq_zero)
open PPT.Bridge.ResolventForm PPT.Bridge.ResolventCount
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [Hermitian K] {A I J : Type} {n : Nat}

theorem Squares.sum_mem (s : List A) (f : A → K) (h : ∀ i ∈ s, Squares (f i)) :
    Squares (total s f) := by
  induction s with
  | nil => exact .zero
  | cons i s ih => exact .add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem natural_nonzero {r : Nat} (h : 0 < r) : (r:K) ≠ 0 := by
  cases r with
  | zero => omega
  | succ r => rw [Semiring.natCast_succ]; exact natural_succ_ne_zero r

theorem projection_cauchy (G : Frame I) (S E : Mat I K) (h : adj S = S)
    (p : Projection G E) (hn : Squares (tr G S))
    {r k : Nat} (hr : k ≤ r) (ht : tr G E = (k:K)) (nz : 0 < r)
    (neg : Squares (-(2 * (tr G S - tr G (mul G S E))))) :
    Squares ((r:K) * hsSquare G S - tr G S * tr G S) := by
  let a := tr G S * (r:K)⁻¹
  have nr := natural_nonzero (K := K) nz
  have ha : Squares a := hn.mul ((Squares.natural r).inverse nr)
  have he : a * (r:K) = tr G S := by
    unfold a
    rw [Semiring.mul_assoc,Field.inv_mul_cancel nr,Semiring.mul_one]
  have z := (Squares.natural r).mul (projection_bound_trace G S E h p ha hr ht neg)
  have eq : (r:K) * (tr G (mul G S S) - 2*a*tr G S + a*a*(r:K)) =
      (r:K) * hsSquare G S - tr G S * tr G S := by
    rw [hsSquare,h]
    have := congrArg (fun t => t * tr G S) he
    have := congrArg (fun t => t*t) he
    grind
  rw [eq] at z
  exact z

omit [Hermitian K] in
theorem total_negative (s : List I) (f : I → K) :
    -(total s f) = total s (fun i => -f i) := by
  have hm (r : K) : (-1:K)*r = -r := by grind
  simpa only [hm] using (total_left s (-1) f).symm

theorem weighted_residual_squares (e : Fin n → Bool) (c : Fin n → Fin n → K)
    (z : Pair n → K)
    (hc : ∀ i j, c j i = bar (c i j)) (hz : ∀ i j, e i ≠ e j → c i j = 0)
    (hd : ∀ i, z (i,i) = 0)
    (hp : ∀ i ∈ samePairs e, z i + c i.1 i.2 * z i.swap = 0) :
    Squares (-(value (frame n) (weighted c) z)) := by
  rw [weighted_value,PPT.Bridge.ResolventForm.split c z hc]
  simp only [hd,sq_zero,Semiring.mul_zero,total_zero,AddCommMonoid.zero_add]
  rw [total_negative]
  apply Squares.sum_mem
  intro i hi
  by_cases h : e i.1 = e i.2
  · have hs : i ∈ samePairs e := List.mem_filter.mpr ⟨hi,by simp [h]⟩
    rw [hp i hs,sq_zero]
    have eq (a b : K) : -(0-a-b) = a+b := by grind
    rw [eq]
    exact .add (.norm _) (.norm _)
  · rw [hz _ _ h,Semiring.zero_mul,Semiring.add_zero,sq_zero]
    have eq (a : K) : -(a-a-0) = 0 := by grind
    rw [eq]
    exact .zero

def weightedRows (c : Fin n → Fin n → K) (B : Pair n → I → K) :
    Sum (Fin n) (Pair n) → I → K
  | .inl i => B (i,i)
  | .inr i => fun j => B i j + c i.1 i.2 * B i.swap j

def weightedSlots (e : Fin n → Bool) : List (Sum (Fin n) (Pair n)) :=
  (List.finRange n).map Sum.inl ++ (samePairs e).map Sum.inr

omit [Hermitian K] in
theorem row_smul (F : Frame I) (a : K) (x : I → K) (E : Mat I K) :
    row F (fun i => a*x i) E = fun i => a * row F x E i := by
  funext j
  simp only [row,Semiring.mul_assoc,total_left]

theorem weighted_residual (G : Frame I) (e : Fin n → Bool) (c : Fin n → Fin n → K)
    (hc : ∀ i j, c j i = bar (c i j)) (hz : ∀ i j, e i ≠ e j → c i j = 0)
    (B : Pair n → I → K) (E : Mat I K)
    (h : ∀ i ∈ weightedSlots e, row G (weightedRows c B i) E = weightedRows c B i) :
    Squares (-(2 * tr G (sandwichForm (frame n) (weighted c) (sub B (mul G B E))))) := by
  let W := sub B (mul G B E)
  have f (j : I) : Squares (-(sandwichForm (frame n) (weighted c) W j j)) := by
    rw [sandwich_diagonal]
    apply weighted_residual_squares e c _ hc hz
    · intro i
      have q := congrFun (h (.inl i)
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))) j
      change mul G B E (i,i) j = B (i,i) j at q
      change B (i,i) j - mul G B E (i,i) j = 0
      grind
    · intro i hi
      have q := h (.inr i) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
      change row G (fun k => B i k + c i.1 i.2 * B i.swap k) E = _ at q
      rw [row_add,row_smul] at q
      have z := congrFun q j
      change mul G B E i j + c i.1 i.2 * mul G B E i.swap j =
        B i j + c i.1 i.2 * B i.swap j at z
      unfold W sub
      grind
  have t : Squares (-(tr G (sandwichForm (frame n) (weighted c) W))) := by
    rw [tr,total_negative]
    exact .sum G.items _ f
  rw [show ∀ x : K, -(2*x) = -x + -x by intro x; grind]
  exact t.add t

theorem weighted_hermitian (c : Fin n → Fin n → K)
    (hc : ∀ i j, c j i = bar (c i j)) : adj (weighted c) = weighted c := by
  funext i j
  by_cases h : i = j.swap
  · subst i
    simp only [weighted,adj,Prod.swap_swap,ite_true,Prod.fst_swap,Prod.snd_swap]
    exact (hc _ _).symm
  · have hh : j ≠ i.swap := by
      intro q
      apply h
      rw [q,Prod.swap_swap]
    simp only [weighted,adj,ite_eq_right hh,ite_eq_right h,Hermitian.bar_zero]

theorem sandwich_self (F : Frame A) (S : Mat A K) (B : A → I → K) (h : adj S = S) :
    adj (sandwichForm F S B) = sandwichForm F S B := by
  unfold sandwichForm
  rw [adj_mul,adj_mul,adj_adj,h,mul_assoc_rect]

/-- The nonzero same-side exchanges supply the entire dimension factor.
Neither a diagonalization nor a square root of the sandwiched matrix is
assumed; the sign of its trace is needed. -/
theorem weighted_pressure (G : Frame I) (e : Fin n → Bool) (c : Fin n → Fin n → K)
    (hn : 0 < n) (hc : ∀ i j, c j i = bar (c i j)) (hz : ∀ i j, e i ≠ e j → c i j = 0)
    (B : Pair n → I → K)
    (ht : Squares (tr G (sandwichForm (frame n) (weighted c) B))) :
    let S := sandwichForm (frame n) (weighted c) B
    Squares (((n+(samePairs e).length:Nat):K) * hsSquare G S - tr G S * tr G S) := by
  dsimp only
  obtain ⟨E,k,p,hr,hk,hfix⟩ := projection_span G (weightedSlots e) (weightedRows c B)
  have h := weighted_residual G e c hc hz B E hfix
  rw [complement _ _ _ _ E p] at h
  simp only [weightedSlots,List.length_append,List.length_map,List.length_finRange] at hr
  exact projection_cauchy G _ E
    (sandwich_self (frame n) _ B (weighted_hermitian _ hc)) p ht hr hk (by omega) h

end PPT.Inertia


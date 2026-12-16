import PPT.Bridge.ResolventCount
import PPT.SwapForm
import PPT.Bridge.Exchange

/-!
# Positive dimension bound for a weighted exchange

The form is written as the sum of its diagonal and unordered-pair
contributions. A positive dimension bound survives every pullback,
even a singular or rectangular one: each possible positive direction
requires one linear row, and their common kernel is nonpositive.
-/

namespace PPT.Bridge.ResolventForm

open Lean.Grind PPT PPT.Trace PPT.Singular PPT.Inertia
open PPT.Bridge.ResolventCount

variable {K : Type} [Field K] [Hermitian K] {n m : Nat}

abbrev V (n : Nat) (K : Type) := Pair n → K

def weighted (c : Fin n → Fin n → K) : Mat (Pair n) K :=
  fun i j => if i = j.swap then c i.1 i.2 else 0

def quadratic (c : Fin n → Fin n → K) (z : V n K) :=
  PPT.total (frame n).items (fun i => bar (z i) * c i.1 i.2 * z i.swap)

theorem split (c : Fin n → Fin n → K) (z : V n K)
    (hc : ∀ i j, c j i = bar (c i j)) :
    quadratic c z =
      PPT.total (List.finRange n) (fun i => c i i * sq (z (i,i))) +
      PPT.total (pairs n) (fun i =>
        sq (z i + c i.1 i.2 * z i.swap) - sq (z i) - sq (c i.1 i.2 * z i.swap)) := by
  unfold quadratic
  rw [split_sum]
  congr 1
  · apply congrArg (PPT.total _)
    funext i
    simp only [Prod.swap,sq]
    grind
  · apply congrArg (PPT.total _)
    funext i
    simp only [Prod.fst_swap, Prod.snd_swap, Prod.swap_swap, sq, hc i.1 i.2,
      Hermitian.bar_add,Hermitian.bar_mul]
    grind

theorem sum_cone {I : Type} (L : List I) (f : I → K) (h : ∀ i ∈ L, Hermitian.cone (f i)) :
    Hermitian.cone (PPT.total L f) := by
  induction L with
  | nil => exact Hermitian.cone_zero
  | cons i L ih =>
    change Hermitian.cone (f i + PPT.total L f)
    exact Hermitian.cone_add _ _ (h i (by simp)) (ih (fun _ hj => h _ (List.mem_cons_of_mem _ hj)))

/-- The selected diagonal rows and one row per nonzero two-by-two block
are sufficient to kill all positive contributions. -/
theorem annihilated_is_nonpositive (e : Fin n → Bool) (c : Fin n → Fin n → K) (z : V n K)
    (hc : ∀ i j, c j i = bar (c i j)) (hz : ∀ i j, e i ≠ e j → c i j = 0)
    (diag_zero : ∀ i, z (i,i) = 0)
    (pair_zero : ∀ i ∈ samePairs e, z i + c i.1 i.2 * z i.swap = 0) :
    Hermitian.cone (-(quadratic c z)) := by
  rw [split c z hc]
  have hdiag : (fun i => c i i * sq (z (i,i))) = fun _ => 0 := by
    funext i
    simp only [diag_zero,sq_zero,Semiring.mul_zero]
  rw [hdiag, PPT.total_zero]
  simp only [AddCommMonoid.zero_add]
  let f : Pair n → K := fun i =>
    sq (z i + c i.1 i.2 * z i.swap) - sq (z i) - sq (c i.1 i.2 * z i.swap)
  have he : -(PPT.total (pairs n) f) = PPT.total (pairs n) (fun i => -f i) := by
    have hm (r : K) : (-1:K)*r = -r := by grind
    simpa only [hm] using (PPT.total_left (pairs n) (-1) f).symm
  change Hermitian.cone (-(PPT.total (pairs n) f))
  rw [he]
  apply sum_cone
  intro i hi
  by_cases h : e i.1 = e i.2
  · have hs : i ∈ samePairs e := List.mem_filter.mpr ⟨hi,by simp [h]⟩
    have hn : -f i = sq (z i) + sq (c i.1 i.2 * z i.swap) := by
      simp only [f,pair_zero i hs,sq_zero]
      grind
    rw [hn]
    exact Hermitian.cone_add _ _ (Hermitian.cone_norm _) (Hermitian.cone_norm _)
  · have hn : -f i = 0 := by
      simp only [f,hz _ _ h,Semiring.zero_mul,Semiring.add_zero,sq_zero]
      grind
    rw [hn]
    exact Hermitian.cone_zero

private def activeRows (e : Fin n → Bool) : List (Sum (Fin n) (Pair n)) :=
  (List.finRange n).map Sum.inl ++ (samePairs e).map Sum.inr

private theorem activeRows_length (e : Fin n → Bool) :
    (activeRows e).length = n + (samePairs e).length := by
  simp [activeRows]

/-- Pullback along any chosen linear columns cannot increase the maximum
positive dimension. In particular, if the columns parameterize the
positive eigenspace of the Hermitian sandwich, their number is bounded
by the count in §4. No inverse or square root of the pullback is needed. -/
theorem positive_dimension_le (e : Fin n → Bool) (c : Fin n → Fin n → K)
    (hc : ∀ i j, c j i = bar (c i j)) (hz : ∀ i j, e i ≠ e j → c i j = 0)
    (B : Pair n → Fin m → K)
    (hpos : ∀ α : Fin m → K, (∃ i, α i ≠ 0) →
      Hermitian.cone (quadratic c (columns B α)) ∧ quadratic c (columns B α) ≠ 0) :
    m ≤ n + (samePairs e).length := by
  rw [← activeRows_length]
  let Q : Sum (Fin n) (Pair n) → Fin m → K :=
    fun r k => match r with
    | .inl i => B (i,i) k
    | .inr p => B p k + c p.1 p.2 * B p.swap k
  apply projection_bound (activeRows e) Q
  intro α hn hv
  obtain ⟨hp,hnz⟩ := hpos α hn
  have hd (i : Fin n) : columns B α (i,i) = 0 := by
    exact hv (.inl i) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))
  have hb (p : Pair n) (hr : p ∈ samePairs e) :
      columns B α p + c p.1 p.2 * columns B α p.swap = 0 := by
    have h := hv (.inr p) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,hr,rfl⟩)))
    unfold Q at h
    change sigma (fun k => (B p k + c p.1 p.2 * B p.swap k) * α k) = 0 at h
    unfold columns
    simp only [sigma_total]
    rw [← PPT.total_left, ← PPT.total_add]
    rw [sigma_total] at h
    rw [← h]
    apply congrArg (PPT.total _)
    funext k
    grind
  have hm := annihilated_is_nonpositive e c _ hc hz hd hb
  exact hnz (Hermitian.pointed _ _ hp hm (by grind))

omit [Hermitian K] in
theorem weighted_apply (c : Fin n → Fin n → K) (z : V n K) (i : Pair n) :
    vector (frame n) (weighted c) z i = c i.1 i.2 * z i.swap := by
  rw [← swap_apply i z]
  unfold vector
  rw [← PPT.total_left]
  apply congrArg (PPT.total _)
  funext j
  simp only [weighted,swapMat,Trace.flip,ident,tensor,eye]
  by_cases h₁ : i.1 = j.2 <;> by_cases h₂ : i.2 = j.1 <;>
    simp [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,h₁,h₂,Semiring.one_mul,Semiring.zero_mul,
      Semiring.mul_zero]

/-- Comparison with the matrix quadratic form, not merely a formal
expression for the diagonal case. -/
theorem weighted_value (c : Fin n → Fin n → K) (z : V n K) :
    value (frame n) (weighted c) z = quadratic c z := by
  unfold value quadratic
  change PPT.total (frame n).items (fun i => vector (frame n) (weighted c) z i * bar (z i)) = _
  apply congrArg (PPT.total _)
  funext i
  rw [weighted_apply]
  grind

/-- Positive dimension bound for any fixed rectangular congruence of the
weighted exchange. Do not assume the PPT square root or Gram factor
to be invertible. -/
theorem sandwich_positive_dimension_le {J : Type} (G : Frame J) (e : Fin n → Bool)
    (c : Fin n → Fin n → K)
    (hc : ∀ i j, c j i = bar (c i j)) (hz : ∀ i j, e i ≠ e j → c i j = 0)
    (B : Pair n → J → K) (X : J → Fin m → K)
    (hp : Definite G (mul (frame n) (adj B) (mul (frame n) (weighted c) B)) X) :
    m ≤ n + (samePairs e).length := by
  apply positive_dimension_le e c hc hz (mul G B X)
  intro α hn
  obtain ⟨hl,hr⟩ := hp α hn
  simp only [pullback,vector_columns,weighted_value] at hl hr
  exact ⟨hl,hr⟩

open PPT.Bridge.Exchange

/-- Fixed congruence and positive-dimension bound for a family of
resolvents, with the opposite-sign zero entries and conjugacy supplied
or established independently by `CoefficientData`. -/
theorem averaged_sandwich_bound {Θ J : Type} (G : Frame J) (E : Average Θ K)
    (V₀ W₀ : Matrix n K) (R : Θ → Matrix n K) (r : Θ → Fin n → K)
    (e : Fin n → Bool)
    (hR : ∀ θ, R θ = mul (Frame.fin n) V₀ (mul (Frame.fin n) (diagonal (r θ)) W₀))
    (hc : ∀ i j, coefficient E r j i = bar (coefficient E r i j))
    (hz : ∀ i j, e i ≠ e j → coefficient E r i j = 0)
    (B : Pair n → J → K) (X : J → Fin m → K)
    (hp : Definite G (mul (frame n) (adj B)
      (mul (frame n) (E.mat (fun θ => exchange (R θ))) B)) X) :
    m ≤ n + (samePairs e).length := by
  let T := tensor (adj W₀) V₀
  let c := coefficient E r
  let D := weighted c
  have hd : E.mat (fun θ => exchange (diagonal (r θ))) = D := by
    funext p q
    obtain ⟨i,j⟩ := p
    obtain ⟨k,l⟩ := q
    rw [averaged_exchange_entry]
    simp [D,weighted,c,Prod.mk.injEq,Prod.swap]
  have hs : E.mat (fun θ => exchange (R θ)) =
      mul (frame n) T (mul (frame n) D (adj T)) := by
    rw [← hd]
    exact averaged_congruence (Frame.fin n) E V₀ W₀ R _ hR
  let C := mul (frame n) (adj T) B
  have hm : mul (frame n) (adj B) (mul (frame n) (E.mat (fun θ => exchange (R θ))) B) =
      mul (frame n) (adj C) (mul (frame n) D C) := by
    rw [hs]
    simp only [C,adj_mul,adj_adj,mul_assoc_rect]
  rw [hm] at hp
  exact sandwich_positive_dimension_le G e c hc hz C X hp

/-- If the supplied positive spectral block is orthonormal, its
orthogonal compression alone establishes the required positivity.
No completeness of the spectral family is needed for an upper bound. -/
theorem averaged_spectral_bound {Θ J : Type} (G : Frame J) (E : Average Θ K)
    (V₀ W₀ : Matrix n K) (R : Θ → Matrix n K) (r : Θ → Fin n → K)
    (e : Fin n → Bool)
    (hR : ∀ θ, R θ = mul (Frame.fin n) V₀ (mul (Frame.fin n) (diagonal (r θ)) W₀))
    (hc : ∀ i j, coefficient E r j i = bar (coefficient E r i j))
    (hz : ∀ i j, e i ≠ e j → coefficient E r i j = 0)
    (B : Pair n → J → K) (X : J → Fin m → K) (z : Fin m → K)
    (hnz : ∀ i, z i ≠ 0)
    (ho : mul G (adj X) X = eye m K)
    (he : let S := mul (frame n) (adj B) (mul (frame n) (E.mat (fun θ => exchange (R θ))) B)
      mul G S X = mul (Frame.fin m) X (PPT.Inertia.diag (fun i => sq (z i)))) :
    m ≤ n + (samePairs e).length := by
  let S := mul (frame n) (adj B) (mul (frame n) (E.mat (fun θ => exchange (R θ))) B)
  have he' : mul G (adj X) (mul G S X) = PPT.Inertia.diag (fun i => sq (z i)) :=
    orthogonal_block G S X _ ho he
  apply averaged_sandwich_bound G E V₀ W₀ R r e hR hc hz B X
  intro α hn
  rw [← vector_fin, ← pullback, he']
  exact positive_diag z α hnz hn

section RealImaginary

open Std

variable {ℝ : Type u} [CommRing ℝ] [LE ℝ] [LT ℝ] [LawfulOrderLT ℝ]
  [IsLinearOrder ℝ] [OrderedRing ℝ]

/-- Coordinate assumptions needed to transport a verified formula in
real and imaginary parts back to an abstract scalar field. -/
structure Parts (K ℝ : Type _) [Field K] [Hermitian K] [CommRing ℝ] where
  re : K → ℝ
  im : K → ℝ
  zero_re : re 0 = 0
  zero_im : im 0 = 0
  bar_re : ∀ z, re (bar z) = re z
  bar_im : ∀ z, im (bar z) = -(im z)
  extensional : ∀ z w, re z = re w → im z = im w → z = w

theorem coefficients_of_parts (P : Parts K ℝ) (e : Fin n → Bool) (x y : Fin n → ℝ)
    (c : Fin n → Fin n → K)
    (h : CoefficientData e x y (fun i j => P.re (c i j)) (fun i j => P.im (c i j))) :
    (∀ i j, c j i = bar (c i j)) ∧ (∀ i j, e i ≠ e j → c i j = 0) := by
  constructor
  · intro i j
    obtain ⟨hl,hr⟩ := swapped_coefficient h i j
    apply P.extensional
    · simpa only [P.bar_re] using hl
    · simpa only [P.bar_im] using hr
  · intro i j hh
    obtain ⟨hl,hr⟩ := opposite_sign_zero h hh
    apply P.extensional
    · simpa only [P.zero_re] using hl
    · simpa only [P.zero_im] using hr

/-- Kernel-checked composition of the coefficient equations, the fixed
congruence, and the bound on the positive spectral dimension. The trace
conversion to `Spectrum` is the separate zero-padding theorem. -/
theorem averaged_spectral_bound_of_parts {Θ J : Type} (G : Frame J) (E : Average Θ K)
    (V₀ W₀ : Matrix n K) (R : Θ → Matrix n K) (r : Θ → Fin n → K)
    (e : Fin n → Bool) (P : Parts K ℝ) (x y : Fin n → ℝ)
    (hR : ∀ θ, R θ = mul (Frame.fin n) V₀ (mul (Frame.fin n) (diagonal (r θ)) W₀))
    (hf : CoefficientData e x y
      (fun i j => P.re (coefficient E r i j)) (fun i j => P.im (coefficient E r i j)))
    (B : Pair n → J → K) (X : J → Fin m → K) (z : Fin m → K)
    (hnz : ∀ i, z i ≠ 0)
    (ho : mul G (adj X) X = eye m K)
    (he : let S := mul (frame n) (adj B) (mul (frame n) (E.mat (fun θ => exchange (R θ))) B)
      mul G S X = mul (Frame.fin m) X (PPT.Inertia.diag (fun i => sq (z i)))) :
    m ≤ n + (samePairs e).length := by
  obtain ⟨hc,hz⟩ := coefficients_of_parts P e x y (coefficient E r) hf
  exact averaged_spectral_bound G E V₀ W₀ R r e hR hc hz B X z hnz ho he

end RealImaginary

end PPT.Bridge.ResolventForm


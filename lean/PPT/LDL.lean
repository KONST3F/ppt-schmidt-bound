import PPT.RationalPSD

/-!
Square rational matrices with positive pivots.

The test is a Schur recursion with exact rational arithmetic. The
soundness proof builds a Gram factor and proves injectivity; it does not
assume Sylvester's criterion or a spectral decomposition.
-/

namespace PPT.Rational
open Lean.Grind
open Lean.Grind.Field.NormNum
open PPT.Trace PPT.Singular
variable {K : Type} [Field K]
variable {A B I J : Type}

def pivots : {n : Nat} → Matrix n Rat → Prop
  | 0, _ => True
  | _n+1, M => 0 < M 0 0 ∧ pivots (reduced M)

/-- Product of the first k pivots, with the empty product equal to one. -/
def pivotProduct : {n : Nat} → Matrix n Rat → Nat → Rat
  | 0, _, _ => 1
  | _n+1, _, 0 => 1
  | _n+1, M, k+1 => M 0 0 * pivotProduct (reduced M) k

/-- Positive successive products are enough: this is how the exact
leading-minor checks enter the recursion. -/
theorem pivots_of_products {n : Nat} (M : Matrix n Rat)
    (h : ∀ k : Fin n, 0 < pivotProduct M (k.val+1)) : pivots M := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hp := h 0
    change 0 < M 0 0 * pivotProduct (reduced M) 0 at hp
    have e : pivotProduct (reduced M) 0 = 1 := by cases n <;> rfl
    rw [e,Rat.mul_one] at hp
    refine ⟨hp,ih (reduced M) ?_⟩
    intro k
    exact (Rat.mul_pos_iff_of_pos_left hp).mp (h k.succ)

instance pivotDecidable {n : Nat} (M : Matrix n Rat) : Decidable (pivots M) := by
  induction n with
  | zero => exact isTrue True.intro
  | succ n ih =>
    change Decidable (0 < M 0 0 ∧ pivots (reduced M))
    letI : Decidable (pivots (reduced M)) := ih (reduced M)
    infer_instance

private theorem cast_add [IsCharP K 0] (a b : Rat) : (cast (a+b) : K) = cast a + cast b :=
  ofRat_add a b
private theorem cast_mul [IsCharP K 0] (a b : Rat) : (cast (a*b) : K) = cast a * cast b :=
  ofRat_mul a b
private theorem cast_div [IsCharP K 0] (a b : Rat) : (cast (a/b) : K) = cast a / cast b :=
  ofRat_div a b
private theorem cast_sub [IsCharP K 0] (a b : Rat) : (cast (a-b) : K) = cast a - cast b :=
  ofRat_sub a b
private theorem cast_inv (a : Rat) : (cast a⁻¹ : K) = (cast a)⁻¹ := ofRat_inv a

theorem reduced_map [IsCharP K 0] {n : Nat} (M : Matrix (n+1) Rat) :
    (map (reduced M) : Matrix n K) = reduced (map M) := by
  funext i j
  unfold map reduced
  rw [cast_sub,cast_mul,cast_div]

theorem reduced_sym {n : Nat} (M : Matrix (n+1) Rat) (hM : ∀ i j, M i j = M j i) :
    ∀ i j, reduced M i j = reduced M j i := by
  intro i j
  unfold reduced
  rw [hM i.succ j.succ,hM 0 j.succ,hM 0 i.succ]
  grind

/-- Positive signed pivots are a certificate of a Gram factor. -/
theorem gram_of_pivots [Hermitian K] [IsCharP K 0] {n : Nat} (M : Matrix n Rat)
    (hM : ∀ i j, M i j=M j i) (hp : pivots M) : HasGram (map M : Matrix n K) := by
  induction n with
  | zero =>
    refine ⟨Fin 0,Frame.fin 0,fun _ _ => 0,?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    rcases hp with ⟨hp0,hpr⟩
    have H := ih (reduced M) (reduced_sym M hM) hpr
    have G := gram_add
      (gram_outer (K:=K) (M 0 0)⁻¹ (show 0 ≤ (M 0 0)⁻¹ from Rat.le_of_lt (Rat.inv_pos.mpr hp0)) (fun i => cast (M i 0)))
      (gram_pad H)
    have z := cast_ne_zero (K:=K) (M 0 0) (by grind)
    suffices E : (fun i j => cast ((M 0 0)⁻¹) * cast (M i 0) * bar (cast (M j 0)) +
      pad (map (reduced M)) i j : Matrix (n+1) K) = map M by
      rwa [E] at G
    funext i j
    rw [bar_cast,cast_inv]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        change (cast (M 0 0) : K)⁻¹ * cast (M 0 0) * cast (M 0 0) + 0 = cast (M 0 0)
        grind
      | succ j =>
        change (cast (M 0 0) : K)⁻¹ * cast (M 0 0) * cast (M j.succ 0) + 0 = cast (M 0 j.succ)
        rw [hM 0 j.succ]
        grind
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        change (cast (M 0 0) : K)⁻¹ * cast (M i.succ 0) * cast (M 0 0) + 0 = cast (M i.succ 0)
        grind
      | succ j =>
        change (cast (M 0 0) : K)⁻¹ * cast (M i.succ 0) * cast (M j.succ 0) +
             (map (reduced M) : Matrix n K) i j = cast (M i.succ j.succ)
        rw [reduced_map]
        unfold reduced map
        rw [hM 0 j.succ]
        grind

/-- The nonzero Schur pivots give a zero-kernel proof independently of
positivity. -/
theorem injective_of_pivots [IsCharP K 0] {n : Nat} (M : Matrix n Rat) (hp : pivots M) :
    ∀ x : Fin n → K, (∀ i, times (map M) x i = 0) → (∀ i, x i=0) := by
  induction n with
  | zero =>
    intro x h i
    exact Fin.elim0 i
  | succ n ih =>
    intro x h i
    rcases hp with ⟨hp0,hpr⟩
    have zn := cast_ne_zero (K:=K) (M 0 0) (by grind)
    let z := (map M : Matrix (n+1) K)
    let y := fun (i : Fin n) => x i.succ
    have ez : extend z 0 y = x := by
      funext i
      induction i using Fin.cases
      · have hv := h 0
        change sigma (fun j => z 0 j * x j) = 0 at hv
        rw [sigma] at hv
        change (0 - sigma (fun j => z 0 j.succ*y j)) / z 0 0 = x 0
        change z 0 0 ≠ 0 at zn
        grind
      · rfl
    have hk (i : Fin n) : times (map (reduced M)) y i = 0 := by
      have hh := h i.succ
      change times z x i.succ = _ at hh
      rw [← ez,extend_succ] at hh
      rw [reduced_map]
      grind
    have hf := ih (reduced M) hpr y hk
    induction i using Fin.cases
    · have h0 := h 0
      unfold times at h0
      rw [sigma] at h0
      have hs : sigma (fun (t : Fin n) => (map M : Matrix (n+1) K) 0 t.succ * x t.succ) = 0 := by
        apply Eq.trans _ (sigma_zero n)
        congr 1
        funext t
        change (map M : Matrix (n+1) K) 0 t.succ * y t = 0
        rw [hf,Semiring.mul_zero]
      change z 0 0 * x 0 + sigma (fun (t : Fin n) => z 0 t.succ * x t.succ) = 0 at h0
      change z 0 0 ≠ 0 at zn
      rw [hs] at h0
      grind
    · rename_i j
      exact hf j

/-- Congruence by a rectangular matrix preserves a Gram factor. -/
theorem gram_sandwich [Hermitian K] (F : Frame B) (U : A → B → K) {M : Mat B K}
    (hM : HasGram M) : HasGram (mul F (mul F U M) (adj U)) := by
  obtain ⟨I,G,X,hX⟩ := hM
  refine ⟨I,G,fun i t => total F.items (fun j => U i j*X j t),?_⟩
  intro i j
  rw [ip_weighted, mul_assoc_rect]
  unfold mul adj
  congr 1
  funext i₀
  rw [ip_weighted_right]
  congr 1
  apply congrArg (total F.items)
  funext j₀
  rw [hX, CommSemiring.mul_comm]

/-- A Gram factor for a supplied block, extended by zeros outside its
row and column index. -/
theorem gram_single_block [Hermitian K] [DecidableEq B] (b : B) {M : Mat A K}
    (hM : HasGram M) : HasGram (fun (i j : B × A) => if i.1=b ∧ j.1=b then M i.2 j.2 else 0) := by
  obtain ⟨I,F,X,hX⟩ := hM
  refine ⟨I,F,fun (i : B × A) => if i.1=b then X i.2 else fun _ => 0,?_⟩
  intro i j
  by_cases hi : i.1=b <;> by_cases hj : j.1=b
  · simp [hi,hj,hX]
  · simp [hi,hj,ip_zero_right]
  · simp [hi,hj,ip_zero_left]
  · simp [hi,hj,ip_zero_left]

theorem gram_sum [Hermitian K] (s : List B) (Q : B → Mat A K) (hQ : ∀ b, HasGram (Q b)) :
    HasGram (fun i j => total s (fun b => Q b i j)) := by
  induction s with
  | nil => exact gram_zero
  | cons b s ih => exact gram_add (hQ b) ih

theorem gram_block_diagonal [Hermitian K] {n : Nat} (Q : Fin n → Mat A K)
    (hQ : ∀ b, HasGram (Q b)) :
    HasGram (fun (i j : Fin n × A) => if i.1=j.1 then Q i.1 i.2 j.2 else 0) := by
  have H := gram_sum (List.finRange n)
    (fun b (i j : Fin n × A) => if i.1=b ∧ j.1=b then Q b i.2 j.2 else 0)
    (fun b => gram_single_block b (hQ b))
  suffices E : (fun (i j : Fin n × A) => total (List.finRange n)
        (fun b => if i.1=b ∧ j.1=b then Q b i.2 j.2 else 0)) =
      (fun i j => if i.1=j.1 then Q i.1 i.2 j.2 else 0) by
    rwa [E] at H
  funext i j
  by_cases h : i.1=j.1
  · simp only [h, and_self, ite_true]
    rw [← sigma_total]
    have Hf (b : Fin n) : (if j.1=b then Q b i.2 j.2 else 0) =
        (if j.1=b then (1:K) else 0) * Q b i.2 j.2 := by grind
    simp only [Hf,sigma_delta]
  · simp only [h,ite_false]
    have E₀ : (fun b => if i.1=b ∧ j.1=b then Q b i.2 j.2 else 0) = fun _ => 0 := by
      funext b
      grind
    rw [E₀,total_zero]

variable {C : Type}
theorem map_mul [IsCharP K 0] (F : Frame B) (U : A → B → Rat) (V : B → C → Rat) :
    (map (mul F U V) : A → C → K) = mul F (map U) (map V) := by
  funext i j
  simp only [map,mul,total_cast,cast_mul]

def diag (n : Nat) (i j : Fin n) : K := if i=j then 1 else 0

theorem map_diag (n : Nat) : (map (diag (K:=Rat) n) : Matrix n K) = diag n := by
  funext i j
  unfold map diag
  split
  · exact cast_one
  · exact cast_zero

theorem mul_diag {n : Nat} (U : Fin n → A → K) :
    mul (Frame.fin n) (diag n) U = U := by
  funext i j
  simp only [mul, Frame.fin, ← sigma_total, diag,sigma_delta]

/-- A rank-r factorization, with a left and a right inverse certifying
that the intermediate coordinate space has dimension exactly r. -/
def RankFactorRight (F : Frame A) (M : Mat A K) (r : Nat) : Prop :=
  ∃ (U : A → Fin r → K) (V : Fin r → A → K) (L : Fin r → A → K) (R : A → Fin r → K),
      M = mul (Frame.fin r) U V ∧ mul F L U = diag r ∧ mul F V R = diag r

theorem map_rank_factor [IsCharP K 0] (F : Frame A) {M : Mat A Rat} {r : Nat}
    (h : RankFactorRight F M r) : RankFactorRight F (map M : Mat A K) r := by
  obtain ⟨U,V,L,R,hM,hL,hR⟩ := h
  refine ⟨map U,map V,map L,map R,?_,?_,?_⟩
  · rw [← map_mul, hM]
  · rw [← map_mul,hL,map_diag]
  · rw [← map_mul,hR,map_diag]

/-- The linear map attached to a rectangular factor. -/
def rectAct (F : Frame B) (U : A → B → K) (x : B → K) (i : A) :=
  total F.items (fun j => U i j*x j)

theorem rect_comp (F : Frame A) (G : Frame B) (U : C → B → K) (V : B → A → K) (x : A → K) :
    rectAct F (mul G U V) x = rectAct G U (rectAct F V x) :=
  congrArg (fun M i => M i ()) (mul_assoc_rect F G U V (fun j (_ : Unit) => x j))

theorem rect_diag {n : Nat} (x : Fin n → K) : rectAct (Frame.fin n) (diag n) x=x := by
  funext i
  simp only [rectAct,Frame.fin,← sigma_total,diag,sigma_delta]

/-- The columns of the first factor give independent coordinates for
every vector in the column range, not just a rank upper bound. -/
theorem rank_factor_range {n : Nat} (F : Frame A) {M : Mat A K} (h : RankFactorRight F M n) :
    ∃ U : A → Fin n → K,
      Function.Injective (rectAct (Frame.fin n) U) ∧
      (∀ y : A → K, (∃ x, rectAct F M x=y) ↔ ∃ z, rectAct (Frame.fin n) U z=y) := by
  obtain ⟨U,V,L,R,hM,hL,hR⟩ := h
  refine ⟨U,?_,?_⟩
  · intro a b h
    have e := congrArg (rectAct F L) h
    rw [← rect_comp, ← rect_comp,hL,rect_diag,rect_diag] at e
    exact e
  · intro y
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨rectAct F V x, by rw [← rect_comp,← hM,hx]⟩
    · rintro ⟨z,hz⟩
      refine ⟨rectAct (Frame.fin n) R z,?_⟩
      rw [hM,rect_comp F (Frame.fin n) U V, ← rect_comp (Frame.fin n) F V R z,hR,rect_diag,hz]

/-- The matrix acts on a coordinate vector via its declared frame. -/
def action (F : Frame A) (M : Mat A K) (x : A → K) (i : A) :=
  total F.items (fun j => M i j*x j)

def NoKernel (F : Frame A) (M : Mat A K) : Prop :=
  ∀ x : A → K, (∀ i, action F M x i=0) → (∀ i, x i=0)

theorem no_kernel_of_pivots [IsCharP K 0] {n : Nat} (M : Matrix n Rat) (hp : pivots M) :
    NoKernel (Frame.fin n) (map M : Matrix n K) := by
  intro x hx
  apply injective_of_pivots M hp x
  intro i
  rw [times,sigma_total]
  exact hx i

/-- On a product frame, an injective multiplication belongs to a
block diagonal matrix when each block is injective. -/
theorem no_kernel_block {n m : Nat} (B : Fin n → Matrix m K)
    (hB : ∀ b, NoKernel (Frame.fin m) (B b)) :
    NoKernel ((Frame.fin n).prod (Frame.fin m))
      (fun i j => if i.1=j.1 then B i.1 i.2 j.2 else 0) := by
  intro x hx p
  have ht (i j : Fin n) (u v : Fin m) :
      (if i=j then B i u v else 0) * x (j,v) =
        (if i=j then (1:K) else 0) * (B i u v*x (i,v)) := by
    split <;> grind
  have ex (i : Fin n) (u : Fin m) : action (Frame.fin m) (B i) (fun v => x (i,v)) u = 0 := by
    have e := hx (i,u)
    unfold action at *
    rw [total_prod] at e
    simpa only [ht,total_left,Frame.fin,← sigma_total,sigma_delta] using e
  exact hB p.1 (fun t => x (p.1,t)) (ex p.1) p.2

/-- The Hermitian quadratic form of an injective Gram matrix is strictly
positive in the cone, for every nonzero vector. -/
theorem strict_of_gram [Hermitian K] (F : Frame A) {M : Mat A K} (hM : HasGram M)
    (hN : NoKernel F M) (x : A → K) (hx : ∃ i, x i ≠ 0) :
    Hermitian.cone (total F.items (fun i => bar (x i) * action F M x i)) ∧
      total F.items (fun i => bar (x i) * action F M x i) ≠ 0 := by
  obtain ⟨I,G,X,hX⟩ := hM
  let y (t : I) := total F.items (fun i => bar (x i)*X i t)
  have he (i : A) : action F M x i = ip G.items (X i) y := by
    unfold action y
    rw [ip_weighted_right]
    apply congrArg (total F.items)
    funext j
    rw [Hermitian.bar_bar,hX,CommSemiring.mul_comm]
  have hv : total F.items (fun i => bar (x i) * action F M x i) = ip G.items y y := by
    simp only [he]
    rw [← ip_weighted]
  rw [hv]
  refine ⟨ip_cone G.items y,?_⟩
  intro h
  have hy := ip_definite G y h
  obtain ⟨i,hi⟩ := hx
  apply hi
  apply hN x _ i
  intro j
  rw [he,hy,ip_zero_right]

theorem total_perm {s t : List A} (h : s.Perm t) (f : A → K) : total s f = total t f := by
  induction h with
  | nil => rfl
  | cons a _ h => exact congrArg (fun z => f a + z) h
  | swap a b t => change f b + (f a + total t f) = f a + (f b + total t f); grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem no_kernel_reindex (F : Frame A) (G : Frame B)
    (p : A → B) (q : B → A) (hp : ∀ j, p (q j) = j) (hq : ∀ i, q (p i) = i)
    (hperm : (F.items.map p).Perm G.items) {M : Mat A K} (hM : NoKernel F M) :
    NoKernel G (fun i j => M (q i) (q j)) := by
  intro x hx j
  have H (i : A) : action F M (fun t => x (p t)) i = 0 := by
    have e := hx (p i)
    unfold action at e ⊢
    rw [← total_perm hperm, total_map] at e
    simpa only [hq] using e
  have E := hM (fun t => x (p t)) H (q j)
  simpa only [hp] using E


attribute [local instance] Semiring.natCast Ring.intCast
def totalInt (s : List A) (f : A → Int) : Int := s.foldr (fun a z => f a + z) 0

def mulInt (F : Frame B) (U : A → B → Int) (V : B → C → Int) : A → C → Int :=
  fun i j => totalInt F.items (fun t => U i t*V t j)

theorem total_intCast (s : List A) (f : A → Int) :
    (↑(totalInt s f) : K) = total s (fun i => (f i : K)) := by
  induction s with
  | nil => exact Ring.intCast_zero
  | cons a t ih =>
    change (↑(f a + totalInt t f) : K) = (f a : K) + total t (fun i => (f i : K))
    rw [Ring.intCast_add,ih]

theorem mul_intCast (F : Frame B) (U : A → B → Int) (V : B → C → Int) :
    (fun i j => (↑(mulInt F U V i j) : K)) =
      mul F (fun i j => (U i j : K)) (fun i j => (V i j : K)) := by
  funext i j
  simp only [mulInt,mul,total_intCast,Ring.intCast_mul]

end PPT.Rational

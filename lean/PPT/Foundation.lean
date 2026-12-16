import Std

/-!
# Gram matrices and lifting an ensemble through a compression

This file uses a commutative field with an involution and a pointed additive
cone containing all squared moduli.  No characteristic or completeness
assumption is needed.  Matrices are indexed by types.  A Gram factor can
have any finite list of columns; a repeated index denotes a repeated column.

We prove the row-Gram alignment lemma directly by rank-one isometries.
Consequently the lifting theorem does not postulate a unitary extension
principle or require square roots in the field.
-/

namespace PPT
open Lean.Grind

/-- Scalar structure used by the Gram arguments. For complex numbers use
conjugation and the cone of nonnegative real numbers in the complex plane. -/
class Hermitian (K : Type) [Field K] where
  bar : K → K
  bar_zero : bar 0 = 0
  bar_one : bar 1 = 1
  bar_add : ∀ x y, bar (x + y) = bar x + bar y
  bar_mul : ∀ x y, bar (x * y) = bar x * bar y
  bar_bar : ∀ x, bar (bar x) = x
  cone : K → Prop
  cone_zero : cone 0
  cone_add : ∀ a b, cone a → cone b → cone (a + b)
  cone_norm : ∀ a, cone (a * bar a)
  pointed : ∀ a b, cone a → cone b → a + b = 0 → a = 0

export Hermitian (bar)
attribute [simp] Hermitian.bar_zero Hermitian.bar_one Hermitian.bar_bar

variable {K : Type} [Field K] [Hermitian K]
variable {I J R S A B : Type}

theorem bar_sub (x y : K) : bar (x - y) = bar x - bar y := by
  have h : bar ((x-y) + y) = bar x := congrArg bar (by grind)
  rw [Hermitian.bar_add] at h
  grind

theorem bar_ne {e : K} (h : e ≠ 0) : bar e ≠ 0 := by
  intro he
  apply h
  simpa using congrArg bar he

/-- A list containing every coordinate. Repetitions are harmless. -/
structure Frame (I : Type) where
  items : List I
  covers : ∀ i, i ∈ items

def Frame.sum (F : Frame I) (G : Frame J) : Frame (Sum I J) where
  items := F.items.map Sum.inl ++ G.items.map Sum.inr
  covers i := by
    cases i with
    | inl i => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,F.covers i,rfl⟩))
    | inr j => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,G.covers j,rfl⟩))

def Frame.bool : Frame Bool where
  items := [false,true]
  covers i := by cases i <;> simp

def Frame.fin (m : Nat) : Frame (Fin m) where
  items := List.finRange m
  covers := List.mem_finRange

def Frame.opt (F : Frame I) : Frame (Option I) where
  items := none :: F.items.map some
  covers i := by
    cases i with
    | none => exact List.mem_cons.mpr (.inl rfl)
    | some i => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i, F.covers i, rfl⟩))

def Frame.prod (F : Frame I) (G : Frame J) : Frame (I × J) where
  items := F.items.flatMap (fun i => G.items.map (fun j => (i,j)))
  covers p := List.mem_flatMap.mpr ⟨p.1, F.covers p.1,
    List.mem_map.mpr ⟨p.2, G.covers p.2, rfl⟩⟩

/-- Inner product, linear in the first variable. -/
def ip (s : List I) (x y : I → K) : K :=
  s.foldr (fun i a => x i * bar (y i) + a) 0

theorem ip_bar (s : List I) (x y : I → K) : bar (ip s x y) = ip s y x := by
  induction s with
  | nil => exact Hermitian.bar_zero
  | cons i s ih =>
    change bar (x i * bar (y i) + ip s x y) = y i * bar (x i) + ip s y x
    rw [Hermitian.bar_add, Hermitian.bar_mul, Hermitian.bar_bar, ih]
    grind

theorem ip_cone (s : List I) (x : I → K) : Hermitian.cone (ip s x x) := by
  induction s with
  | nil => exact Hermitian.cone_zero
  | cons i s ih => exact Hermitian.cone_add _ _ (Hermitian.cone_norm _) ih

theorem ip_definite_aux (s : List I) (x : I → K) (h : ip s x x = 0) :
    ∀ i ∈ s, x i = 0 := by
  induction s with
  | nil => simp
  | cons j s ih =>
    change x j * bar (x j) + ip s x x = 0 at h
    have hn := Hermitian.pointed _ _ (Hermitian.cone_norm (x j)) (ip_cone s x) h
    have hj : x j = 0 := by
      by_cases e : x j = 0
      · exact e
      · have hb := bar_ne e
        grind
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · exact hj
    · exact ih (by grind) i hm

theorem ip_definite (F : Frame I) (x : I → K) (h : ip F.items x x = 0) :
    x = fun _ => 0 :=
  funext (fun i => ip_definite_aux F.items x h i (F.covers i))

theorem ip_mix (s : List I) (x y z : I → K) (a b : K) :
    ip s (fun i => a * x i + b * y i) z = a * ip s x z + b * ip s y z := by
  induction s with
  | nil => change 0 = a * 0 + b * 0; grind
  | cons i s ih =>
    simp only [ip, List.foldr_cons] at ih ⊢
    rw [ih]
    grind

theorem ip_mix_right (s : List I) (x y z : I → K) (a b : K) :
    ip s z (fun i => a * x i + b * y i) = bar a * ip s z x + bar b * ip s z y := by
  rw [← ip_bar, ip_mix, Hermitian.bar_add, Hermitian.bar_mul, Hermitian.bar_mul,
      ip_bar, ip_bar]

theorem ip_diff (s : List I) (x y z : I → K) (a : K) :
    ip s (fun i => x i - a * y i) z = ip s x z - a * ip s y z := by
  induction s with
  | nil => change 0 = 0 - a * 0; grind
  | cons i s ih =>
    simp only [ip, List.foldr_cons] at ih ⊢
    rw [ih]
    grind

theorem ip_diff_right (s : List I) (x y z : I → K) (a : K) :
    ip s z (fun i => x i - a * y i) = ip s z x - bar a * ip s z y := by
  rw [← ip_bar, ip_diff, bar_sub, Hermitian.bar_mul, ip_bar, ip_bar]

/-- Reflection with a phase: equal norm rows can be aligned while fixing
every row on which they induce the same functional. -/
theorem align_one (F : Frame I) {x y : I → K} (hn : ip F.items x x = ip F.items y y) :
    ∃ U : (I → K) → (I → K),
      (∀ a b, ip F.items (U a) (U b) = ip F.items a b) ∧ U x = y ∧
      (∀ z, ip F.items z x = ip F.items z y → U z = z) := by
  by_cases eq : x = y
  · exact ⟨id, fun _ _ => rfl, eq, fun _ _ => rfl⟩
  let d := fun i => x i - (1:K) * y i
  let e := ip F.items x d
  have ee : ip F.items d d = e + bar e := by
    unfold e d
    rw [ip_diff, ip_diff_right, ip_diff_right, Hermitian.bar_one, bar_sub,
      Hermitian.bar_mul, Hermitian.bar_one, ip_bar, ip_bar]
    grind
  have ne : e ≠ 0 := by
    intro h
    rw [h, Hermitian.bar_zero] at ee
    have hd := ip_definite F d (by grind)
    apply eq
    funext i
    have hi := congrFun hd i
    change x i - 1 * y i = 0 at hi
    grind
  let r := fun z => ip F.items z d / e
  have hr (z : I → K) : r z * e = ip F.items z d := by unfold r; grind
  have hs (z : I → K) : bar (r z) * bar e = ip F.items d z := by
    rw [← Hermitian.bar_mul, hr, ip_bar]
  refine ⟨fun z i => z i - r z * d i, ?_, ?_, ?_⟩
  · intro a b
    rw [ip_diff, ip_diff_right _ b d a (r b), ip_diff_right _ b d d (r b), ee, ← hr a, ← hs b]
    grind
  · have rx : r x = 1 := by unfold r; change e / e = 1; grind
    funext i
    change x i - r x * (x i - 1 * y i) = y i
    grind
  · intro z hz
    have rz : r z = 0 := by
      have hh := hr z
      have hz0 : ip F.items z d = 0 := by
        unfold d
        rw [ip_diff_right, Hermitian.bar_one, hz]
        grind
      grind
    funext i
    change z i - r z * d i = z i
    grind

/-- Align all retained rows, preserving the Gram matrix even at rows not
in the compression. This includes rank-deficient Gram matrices. -/
theorem align_rows (F : Frame I) (s : List S) (p : S → R) (X : R → I → K)
    (Y : S → I → K) (g : ∀ i j, ip F.items (X (p i)) (X (p j)) = ip F.items (Y i) (Y j)) :
    ∃ Z : R → I → K, (∀ a b, ip F.items (Z a) (Z b) = ip F.items (X a) (X b)) ∧
        ∀ i ∈ s, Z (p i) = Y i := by
  induction s with
  | nil => exact ⟨X, fun _ _ => rfl, by simp⟩
  | cons i s ih =>
    obtain ⟨Z,hZ,hfix⟩ := ih
    obtain ⟨U,his,hU,hunch⟩ := align_one F ((hZ (p i) (p i)).trans (g i i))
    refine ⟨fun a => U (Z a), fun a b => (his (Z a) (Z b)).trans (hZ a b), ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · exact hU
    · apply Eq.trans _ (hfix j hm)
      apply hunch
      rw [hZ, g, hfix j hm]

theorem ip_append (s t : List I) (x y : I → K) :
    ip (s ++ t) x y = ip s x y + ip t x y := by
  induction s with
  | nil => change ip t x y = 0 + ip t x y; grind
  | cons i s ih =>
    change x i * bar (y i) + ip (s ++ t) x y =
      x i * bar (y i) + ip s x y + ip t x y
    rw [ih]
    grind

theorem ip_map (s : List I) (f : I → J) (x y : J → K) :
    ip (s.map f) x y = ip s (fun i => x (f i)) (fun i => y (f i)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [ip,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih]

theorem ip_sum (F : Frame I) (G : Frame J) (x y : Sum I J → K) :
    ip (F.sum G).items x y =
    ip F.items (fun i => x (.inl i)) (fun i => y (.inl i)) +
    ip G.items (fun j => x (.inr j)) (fun j => y (.inr j)) := by
  unfold Frame.sum
  rw [ip_append, ip_map, ip_map]

theorem ip_zero_left (s : List I) (x : I → K) : ip s (fun _ => 0) x = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change 0 * bar (x i) + ip s (fun _ => 0) x = 0
    grind

theorem ip_zero_right (s : List I) (x : I → K) : ip s x (fun _ => 0) = 0 := by
  rw [← ip_bar, ip_zero_left, Hermitian.bar_zero]

theorem pad_isometries (F : Frame I) (G : Frame J) (x y : I → K) (z w : J → K) :
    ip (F.sum G).items (Sum.elim x (fun _ => 0)) (Sum.elim y (fun _ => 0)) =
      ip F.items x y ∧
    ip (F.sum G).items (Sum.elim (fun _ => 0) z) (Sum.elim (fun _ => 0) w) =
      ip G.items z w := by
  rw [ip_sum, ip_sum]
  change ip F.items x y + ip G.items (fun _ => (0:K)) (fun _ => 0) = ip F.items x y ∧
    ip F.items (fun _ => (0:K)) (fun _ => 0) + ip G.items z w = ip G.items z w
  rw [ip_zero_left, ip_zero_left]
  grind

/-- A bipartite coefficient array. -/
abbrev State (A B K : Type) := (A × B) → (A × B) → K

/-- Positive semidefiniteness in Gram form. -/
def Positive (ρ : State A B K) : Prop :=
  ∃ (I : Type) (F : Frame I) (X : A × B → I → K), ∀ i j, ip F.items (X i) (X j) = ρ i j

/-- Compression (or reindexing) on the first subsystem. -/
def restrictLeft (ρ : State A B K) (p : S → A) : State S B K :=
  fun i j => ρ (p i.1, i.2) (p j.1, j.2)

/-- Partial transpose on the first subsystem. -/
def gamma (ρ : State A B K) : State A B K :=
  fun i j => ρ (j.1, i.2) (i.1, j.2)

def IsPPT (ρ : State A B K) : Prop := Positive ρ ∧ Positive (gamma ρ)

theorem restrict_positive {ρ : State A B K} (h : Positive ρ) (p : S → A) :
    Positive (restrictLeft ρ p) := by
  obtain ⟨I,F,X,hX⟩ := h
  exact ⟨I,F,fun i => X (p i.1,i.2), fun _ _ => hX _ _⟩

theorem restrict_ppt {ρ : State A B K} (h : IsPPT ρ) (p : S → A) :
    IsPPT (restrictLeft ρ p) :=
  ⟨restrict_positive h.1 p, restrict_positive h.2 p⟩

/-- Includes the zero vector. -/
def Product (x : A × B → K) : Prop :=
  ∃ (a : A → K) (b : B → K), ∀ i j, x (i,j) = a i * b j

def Separable (ρ : State A B K) : Prop :=
  ∃ (I : Type) (F : Frame I) (X : A × B → I → K),
    (∀ i j, ip F.items (X i) (X j) = ρ i j) ∧ ∀ t, Product (fun i => X i t)

def sigma : {n : Nat} → (Fin n → K) → K
  | 0,_ => 0
  | n+1,f => f 0 + sigma (fun i : Fin n => f i.succ)

omit [Hermitian K] in
theorem sigma_zero (n : Nat) : sigma (fun _ : Fin n => (0:K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sigma, ih]; grind

omit [Hermitian K] in
theorem sigma_delta {n : Nat} (i : Fin n) (f : Fin n → K) :
    sigma (fun j => (if i = j then (1:K) else 0) * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [sigma, ↓reduceIte, (fun i : Fin n => Ne.symm i.succ_ne_zero), Semiring.one_mul, Semiring.zero_mul,
        sigma_zero, Semiring.add_zero]
    | succ i =>
      simp only [sigma, Fin.succ_ne_zero, ↓reduceIte, Semiring.zero_mul, Fin.succ_inj]
      rw [ih i (fun j => f j.succ)]
      grind

/-- Schmidt rank at most r, by a sum of r product vectors. -/
def RankLE (r : Nat) (x : A × B → K) : Prop :=
  ∃ (a : Fin r → A → K) (b : Fin r → B → K),
    ∀ i j, x (i,j) = sigma (fun t => a t i * b t j)

/-- Schmidt number at most r, by a finite ensemble. -/
def SchmidtLE (r : Nat) (ρ : State A B K) : Prop :=
  ∃ (I : Type) (F : Frame I) (X : A × B → I → K),
    (∀ i j, ip F.items (X i) (X j) = ρ i j) ∧
    ∀ t, RankLE r (fun i => X i t)

omit [Hermitian K] in
/-- Adding m rows to a product vector increases rank by at most m. -/
theorem rank_lift {m : Nat} (x : Sum S (Fin m) × B → K)
    (h : Product (fun i : S × B => x (.inl i.1,i.2))) : RankLE (m+1) x := by
  obtain ⟨a,b,hab⟩ := h
  let L : Fin (m+1) → Sum S (Fin m) → K :=
    Fin.cases (Sum.elim a (fun _ => 0))
      (fun t => Sum.elim (fun _ => 0) (fun u => if u=t then 1 else 0))
  let R : Fin (m+1) → B → K :=
    Fin.cases b (fun t j => x (.inr t,j))
  refine ⟨L,R,?_⟩
  intro i j
  rw [sigma]
  cases i with
  | inl i =>
    change x (.inl i,j) = a i * b j + sigma (fun t : Fin m => (0:K) * x (.inr t,j))
    simp only [Semiring.zero_mul, sigma_zero, Semiring.add_zero]
    exact hab i j
  | inr i =>
    change x (.inr i,j) =
      (0:K) * b j + sigma (fun t : Fin m => (if i=t then 1 else 0) * x (.inr t,j))
    rw [sigma_delta i (fun t => x (.inr t,j))]
    grind

/-- The lifting lemma for an arbitrary retained plane and m omitted rows.
All matrices, including the compressed zero matrix, are allowed. -/
theorem schmidt_lift {m : Nat} {ρ : State (Sum S (Fin m)) B K}
    (rows : Frame (S × B)) (h : Positive ρ) (sep : Separable (restrictLeft ρ Sum.inl)) :
    SchmidtLE (m+1) ρ := by
  obtain ⟨I,F,X,hX⟩ := h
  obtain ⟨J,G,Y,hY,hProd⟩ := sep
  let p := fun i : S × B => ((Sum.inl i.1 : Sum S (Fin m)),i.2)
  let X' := fun r => Sum.elim (X r) (fun _ : J => (0:K))
  let Y' := fun r => Sum.elim (fun _ : I => (0:K)) (Y r)
  have gramX (i j) : ip (F.sum G).items (X' i) (X' j) = ρ i j :=
    (pad_isometries F G (X i) (X j) (fun _ => 0) (fun _ => 0)).1.trans (hX i j)
  have gramY (i j) : ip (F.sum G).items (Y' i) (Y' j) = ρ (p i) (p j) :=
    (pad_isometries F G (fun _ => 0) (fun _ => 0) (Y i) (Y j)).2.trans (hY i j)
  obtain ⟨Z,hZ,hfix⟩ := align_rows (F.sum G) rows.items p X' Y'
    (fun i j => (gramX _ _).trans (gramY i j).symm)
  refine ⟨Sum I J,F.sum G,Z,fun a b => (hZ a b).trans (gramX _ _), ?_⟩
  intro t
  apply rank_lift
  change Product (fun i : S × B => Z (p i) t)
  have fixed (i) : Z (p i) = Y' i := hfix i (rows.covers i)
  simp only [fixed]
  cases t with
  | inl i =>
    refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    intro _ _
    change (0:K) = 0 * 0
    grind
  | inr j => exact hProd j

end PPT

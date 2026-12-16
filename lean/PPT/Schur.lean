import PPT.Foundation

/-!
# Normalized elimination over a two-plane

The first subsystem is indexed by two labels. The pivot line in the second
subsystem is indexed by `none`. The two couplings are diagonal in a chosen
basis of the first subsystem. The basis change can be different at each step.
-/

namespace PPT
open Lean.Grind
variable {K : Type} [Field K] [Hermitian K]
variable {A B I : Type}

theorem separable_sum {ρ σ : State A B K} (h : Separable ρ) (k : Separable σ) :
    Separable (fun i j => ρ i j + σ i j) := by
  obtain ⟨I,F,X,hX,hx⟩ := h
  obtain ⟨J,G,Y,hY,hy⟩ := k
  refine ⟨Sum I J,F.sum G,fun i => Sum.elim (X i) (Y i), ?_, ?_⟩
  · intro i j
    rw [ip_sum]
    change ip F.items (X i) (X j) + ip G.items (Y i) (Y j) = ρ i j + σ i j
    rw [hX,hY]
  · intro t
    cases t with
    | inl i => exact hx i
    | inr j => exact hy j

/-- Inclusion into the complement of the pivot line. -/
def pad (T : State A B K) : State A (Option B) K :=
  fun i j => match i.2, j.2 with
    | some u, some v => T (i.1,u) (j.1,v)
    | _,_ => 0

theorem pad_separable {T : State A B K} (h : Separable T) : Separable (pad T) := by
  obtain ⟨I,F,X,hX,hx⟩ := h
  let Y : A × Option B → I → K := fun p => match p.2 with
    | none => fun _ => 0
    | some b => X (p.1,b)
  refine ⟨I,F,Y,?_,?_⟩
  · rintro ⟨a,_|u⟩ ⟨b,_|v⟩
    · exact ip_zero_left _ _
    · exact ip_zero_left _ _
    · exact ip_zero_right _ _
    · exact hX _ _
  · intro t
    obtain ⟨a,b,hab⟩ := hx t
    refine ⟨a,fun u => Option.elim u 0 b,?_⟩
    intro i j
    cases j with
    | none => exact (Semiring.mul_zero _).symm
    | some j => exact hab i j

/-- Row-wise extension of the two coupling vectors by their leading one. -/
def entry (z : Bool → B → K) (u : Bool × Option B) : K :=
  Option.elim u.2 1 (z u.1)

/-- The Gram matrix of the two diagonal columns of the normalized pivot. -/
def pivot (z : Bool → B → K) : State Bool (Option B) K :=
  fun u v => if u.1 = v.1 then entry z u * bar (entry z v) else 0

theorem pivot_separable (z : Bool → B → K) : Separable (pivot z) := by
  let X := fun u : Bool × Option B => fun t : Bool =>
    if u.1 = t then entry z u else (0:K)
  refine ⟨Bool,Frame.bool,X,?_,?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩
    cases a <;> cases b <;>
      simp [ip, Frame.bool, X, pivot, Semiring.zero_mul, Semiring.mul_zero,
        Semiring.add_zero] <;> grind
  · intro t
    refine ⟨fun i => if i=t then 1 else 0, fun u => entry z (t,u), ?_⟩
    intro i j
    by_cases h : i=t
    · subst i
      simp [X, Semiring.one_mul]
    · simp [X,h, Semiring.zero_mul]

def block (z : Bool → B → K) (T : State Bool B K) : State Bool (Option B) K :=
  fun u v => pivot z u v + pad T u v

theorem block_separable (z : Bool → B → K) {T : State Bool B K} (h : Separable T) :
    Separable (block z T) :=
  separable_sum (pivot_separable z) (pad_separable h)

theorem gamma_block (z : Bool → B → K) (T : State Bool B K) :
    gamma (block z T) = block z (gamma T) := by
  funext u v
  obtain ⟨a,x⟩ := u
  obtain ⟨b,y⟩ := v
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

/-- Subtracting the pivot row from each corresponding row of a Gram factor
constructs a Gram factor for the Schur complement. -/
theorem schur_positive {z : Bool → B → K} {T : State Bool B K}
    (h : Positive (block z T)) : Positive T := by
  obtain ⟨I,F,X,hX⟩ := h
  let Y := fun i : Bool × B => fun t =>
    X (i.1,some i.2) t - z i.1 i.2 * X (i.1,none) t
  refine ⟨I,F,Y,?_⟩
  rintro ⟨a,u⟩ ⟨b,v⟩
  change ip F.items (fun t => X (a,some u) t - z a u * X (a,none) t)
    (fun t => X (b,some v) t - z b v * X (b,none) t) = T (a,u) (b,v)
  rw [ip_diff, ip_diff_right, ip_diff_right, hX,hX,hX,hX]
  by_cases eq : a = b
  · subst b
    simp only [block,pivot,pad,entry,Option.elim, ↓reduceIte,Hermitian.bar_one]
    grind
  · simp only [block,pivot,pad,eq, ↓reduceIte]
    grind

theorem schur_ppt {z : Bool → B → K} {T : State Bool B K}
    (h : IsPPT (block z T)) : IsPPT T := by
  have g := h.2
  rw [gamma_block] at g
  exact ⟨schur_positive h.1, schur_positive g⟩

/-- Local congruence by a two-by-two matrix on the first subsystem. -/
def filterLeft (H : Bool → Bool → K) (ρ : State Bool B K) : State Bool B K :=
  fun i j =>
    H i.1 false * (bar (H j.1 false) * ρ (false,i.2) (false,j.2) +
                   bar (H j.1 true) * ρ (false,i.2) (true,j.2)) +
    H i.1 true * (bar (H j.1 false) * ρ (true,i.2) (false,j.2) +
                  bar (H j.1 true) * ρ (true,i.2) (true,j.2))

def filterRows (H : Bool → Bool → K) (X : Bool × B → I → K) :
    Bool × B → I → K :=
  fun i t => H i.1 false * X (false,i.2) t + H i.1 true * X (true,i.2) t

theorem filter_factor (H : Bool → Bool → K) (F : Frame I) (X : Bool × B → I → K)
    {ρ : State Bool B K} (hX : ∀ i j, ip F.items (X i) (X j) = ρ i j) (i j) :
    ip F.items (filterRows H X i) (filterRows H X j) = filterLeft H ρ i j := by
  unfold filterRows filterLeft
  rw [ip_mix,ip_mix_right,ip_mix_right,hX,hX,hX,hX]

theorem filter_positive (H : Bool → Bool → K) {ρ : State Bool B K} (h : Positive ρ) :
    Positive (filterLeft H ρ) := by
  obtain ⟨I,F,X,hX⟩ := h
  exact ⟨I,F,filterRows H X,filter_factor H F X hX⟩

theorem filter_separable (H : Bool → Bool → K) {ρ : State Bool B K} (h : Separable ρ) :
    Separable (filterLeft H ρ) := by
  obtain ⟨I,F,X,hX,hx⟩ := h
  refine ⟨I,F,filterRows H X,filter_factor H F X hX,?_⟩
  intro t
  obtain ⟨a,b,hab⟩ := hx t
  refine ⟨fun i => H i false * a false + H i true * a true, b,?_⟩
  intro i j
  unfold filterRows
  change H i false * X (false,j) t + H i true * X (true,j) t =
    (H i false * a false + H i true * a true) * b j
  change ∀ a₀ b₀, X (a₀,b₀) t = a a₀ * b b₀ at hab
  rw [hab,hab]
  grind

theorem gamma_filter (H : Bool → Bool → K) (ρ : State Bool B K) :
    gamma (filterLeft H ρ) = filterLeft (fun i j => bar (H i j)) (gamma ρ) := by
  funext i j
  simp only [gamma,filterLeft,Hermitian.bar_bar]
  grind

theorem filter_ppt (H : Bool → Bool → K) {ρ : State Bool B K} (h : IsPPT ρ) :
    IsPPT (filterLeft H ρ) := by
  refine ⟨filter_positive H h.1, ?_⟩
  rw [gamma_filter]
  exact filter_positive _ h.2

/-- A reversible local normalization with diagonal couplings; the matrices
witness both the normalized state and its recovery, not any positivity fact. -/
def Elimination (ρ : State Bool (Option B) K) (T : State Bool B K) : Prop :=
  ∃ (H G : Bool → Bool → K) (z : Bool → B → K),
    filterLeft H ρ = block z (filterLeft H T) ∧
    filterLeft G (block z (filterLeft H T)) = ρ ∧ filterLeft G (filterLeft H T) = T

theorem Elimination.forward {ρ : State Bool (Option B) K} {T : State Bool B K}
    (e : Elimination ρ T) (h : IsPPT ρ) : IsPPT T := by
  obtain ⟨H,G,z,hH,_,hG⟩ := e
  have hn := filter_ppt H h
  rw [hH] at hn
  exact hG ▸ filter_ppt G (schur_ppt hn)

theorem Elimination.backward {ρ : State Bool (Option B) K} {T : State Bool B K}
    (e : Elimination ρ T) (h : Separable T) : Separable ρ := by
  obtain ⟨H,G,z,_,hG,_⟩ := e
  rw [← hG]
  exact filter_separable G (block_separable z (filter_separable H h))

/-- The two eliminations can use unrelated normalizations. -/
theorem two_steps {ρ : State Bool (Option (Option B)) K}
    {T : State Bool (Option B) K} {U : State Bool B K}
    (e : Elimination ρ T) (f : Elimination T U) (h : IsPPT ρ)
    (low : ∀ τ : State Bool B K, IsPPT τ → Separable τ) : Separable ρ :=
  e.backward (f.backward (low U (f.forward (e.forward h))))

abbrev A5 := Sum Bool (Fin 3)
abbrev B5 := Option (Option (Fin 3))

/-- Dimension five in an adapted basis. The geometric existence of the
two eliminations and the 2-by-3 separability criterion are separate inputs. -/
theorem five_of_eliminations {ρ : State A5 B5 K} (h : IsPPT ρ)
    {T : State Bool (Option (Fin 3)) K} {U : State Bool (Fin 3) K}
    (e : Elimination (restrictLeft ρ Sum.inl) T) (f : Elimination T U)
    (low : ∀ τ : State Bool (Fin 3) K, IsPPT τ → Separable τ) : SchmidtLE 4 ρ :=
  schmidt_lift (Frame.bool.prod (Frame.fin 3).opt.opt) h.1
    (two_steps e f (restrict_ppt h Sum.inl) low)

end PPT

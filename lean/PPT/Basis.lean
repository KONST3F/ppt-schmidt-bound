import PPT.Schur

/-!
# Local coordinate changes

The finite sums here act on arbitrary index sets with a supplied finite frame.
For an actual basis transformation each index is enumerated once.
Neither preservation lemma assumes the local matrix is invertible.
-/

namespace PPT
open Lean.Grind
variable {K : Type} [Field K]
variable {A B C D I J : Type}

def total (s : List I) (f : I → K) : K :=
  s.foldr (fun i z => f i + z) 0

theorem total_zero (s : List I) : total s (fun _ => (0:K)) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => change 0 + total s (fun _ => (0:K)) = 0; grind

theorem total_add (s : List I) (f g : I → K) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => change 0 = (0:K) + 0; grind
  | cons i s ih =>
    change f i + g i + total s (fun i => f i + g i) = f i + total s f + (g i + total s g)
    grind

theorem total_left (s : List I) (a : K) (f : I → K) :
    total s (fun i => a * f i) = a * total s f := by
  induction s with
  | nil => change 0 = a * 0; grind
  | cons i s ih =>
    change a * f i + total s (fun i => a * f i) = a * (f i + total s f)
    grind

theorem total_right (s : List I) (a : K) (f : I → K) :
    total s (fun i => f i * a) = total s f * a := by
  induction s with
  | nil => change 0 = 0 * a; grind
  | cons i s ih =>
    change f i * a + total s (fun i => f i * a) = (f i + total s f) * a
    grind

theorem total_swap (s : List I) (t : List J) (f : I → J → K) :
    total s (fun i => total t (f i)) = total t (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil => exact (total_zero t).symm
  | cons i s ih =>
    change total t (f i) + total s (fun i => total t (f i)) =
      total t (fun j => f i j + total s (fun i => f i j))
    rw [total_add,ih]

theorem total_sigma (s : List I) {n : Nat} (f : I → Fin n → K) :
    total s (fun i => sigma (f i)) = sigma (fun t => total s (fun i => f i t)) := by
  induction n with
  | zero => exact total_zero s
  | succ n ih =>
    simp only [sigma]
    rw [total_add,ih (fun i j => f i j.succ)]

variable [Hermitian K]

theorem ip_weighted (s : List I) (t : List J) (a : I → K) (x : I → J → K) (y : J → K) :
    ip t (fun j => total s (fun i => a i * x i j)) y =
      total s (fun i => a i * ip t (x i) y) := by
  induction s with
  | nil => exact ip_zero_left _ _
  | cons i s ih =>
    let z := fun j => total s (fun k => a k * x k j)
    change ip t (fun j => a i * x i j + z j) y =
      a i * ip t (x i) y + total s (fun k => a k * ip t (x k) y)
    have h : (fun j => a i * x i j + z j) = (fun j => a i * x i j + 1 * z j) := by
      funext j
      rw [Semiring.one_mul]
    rw [h,ip_mix,Semiring.one_mul]
    exact congrArg (fun u => a i * ip t (x i) y + u) ih

theorem total_bar (s : List I) (f : I → K) :
    bar (total s f) = total s (fun i => bar (f i)) := by
  induction s with
  | nil => exact Hermitian.bar_zero
  | cons i s ih =>
    change bar (f i + total s f) = bar (f i) + total s (fun j => bar (f j))
    rw [Hermitian.bar_add,ih]

theorem ip_weighted_right (s : List I) (t : List J) (a : I → K) (x : I → J → K)
    (y : J → K) :
    ip t y (fun j => total s (fun i => a i * x i j)) =
      total s (fun i => bar (a i) * ip t y (x i)) := by
  rw [← ip_bar,ip_weighted,total_bar]
  simp only [Hermitian.bar_mul,ip_bar]

def act (F : Frame A) (H : C → A → K) (ρ : State A B K) : State C B K :=
  fun i j => total F.items (fun a => H i.1 a *
    total F.items (fun b => bar (H j.1 b) * ρ (a,i.2) (b,j.2)))

def mix (F : Frame A) (H : C → A → K) (X : A × B → I → K) : C × B → I → K :=
  fun i t => total F.items (fun a => H i.1 a * X (a,i.2) t)

theorem act_gram (F : Frame A) (H : C → A → K) (G : Frame I) (X : A × B → I → K)
    {ρ : State A B K} (h : ∀ i j, ip G.items (X i) (X j) = ρ i j) (i j) :
    ip G.items (mix F H X i) (mix F H X j) = act F H ρ i j := by
  unfold mix act
  rw [ip_weighted F.items G.items (H i.1) (fun a => X (a,i.2))]
  simp only [ip_weighted_right F.items G.items (H j.1) (fun a => X (a,j.2)),h]

theorem act_positive (F : Frame A) (H : C → A → K) {ρ : State A B K}
    (h : Positive ρ) : Positive (act F H ρ) := by
  obtain ⟨I,G,X,hX⟩ := h
  exact ⟨I,G,mix F H X,act_gram F H G X hX⟩

theorem act_gamma (F : Frame A) (H : C → A → K) (ρ : State A B K) :
    gamma (act F H ρ) = act F (fun i a => bar (H i a)) (gamma ρ) := by
  funext i j
  simp only [act,gamma,Hermitian.bar_bar]
  simp only [← total_left]
  rw [total_swap F.items F.items
    (fun a b => H j.1 a * (bar (H i.1 b) * ρ (a,i.2) (b,j.2)))]
  apply congrArg (total F.items)
  funext b
  apply congrArg (total F.items)
  funext a
  grind

theorem act_ppt (F : Frame A) (H : C → A → K) {ρ : State A B K}
    (h : IsPPT ρ) : IsPPT (act F H ρ) := by
  refine ⟨act_positive F H h.1, ?_⟩
  rw [act_gamma]
  exact act_positive _ _ h.2

omit [Hermitian K] in
theorem mix_rank {r : Nat} (F : Frame A) (H : C → A → K) (X : A × B → I → K)
    (t : I) (h : RankLE r (fun i => X i t)) : RankLE r (fun i => mix F H X i t) := by
  obtain ⟨a,b,hab⟩ := h
  change ∀ i j, X (i,j) t = sigma (fun u => a u i * b u j) at hab
  refine ⟨fun u i => total F.items (fun k => H i k * a u k),b,?_⟩
  intro i j
  change total F.items (fun k => H i k * X (k,j) t) =
    sigma (fun u => total F.items (fun k => H i k * a u k) * b u j)
  simp only [hab,← total_right]
  rw [← total_sigma F.items (fun k u => H i k * a u k * b u j)]
  apply congrArg (total F.items)
  funext k
  generalize H i k = q
  clear hab
  induction r with
  | zero => change q*0 = 0; grind
  | succ r ih =>
    simp only [sigma]
    have h := ih (fun u => a u.succ) (fun u => b u.succ)
    grind

theorem act_schmidt {r : Nat} (F : Frame A) (H : C → A → K) {ρ : State A B K}
    (h : SchmidtLE r ρ) : SchmidtLE r (act F H ρ) := by
  obtain ⟨I,G,X,hX,hx⟩ := h
  exact ⟨I,G,mix F H X,act_gram F H G X hX,fun t => mix_rank F H X t (hx t)⟩

def swap (ρ : State A B K) : State B A K := fun i j => ρ i.swap j.swap

theorem swap_schmidt {r : Nat} {ρ : State A B K} (h : SchmidtLE r ρ) :
    SchmidtLE r (swap ρ) := by
  obtain ⟨I,G,X,hX,hx⟩ := h
  refine ⟨I,G,fun i => X i.swap, fun _ _ => hX _ _,?_⟩
  intro t
  obtain ⟨a,b,hab⟩ := hx t
  refine ⟨b,a,fun i j => ?_⟩
  change X (j,i) t = sigma (fun u => b u i * a u j)
  change ∀ i j, X (i,j) t = sigma (fun u => a u i * b u j) at hab
  rw [hab]
  apply congrArg sigma
  funext u
  grind

theorem ip_conjugate (s : List I) (x y : I → K) :
    ip s (fun i => bar (x i)) (fun i => bar (y i)) = ip s y x := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [ip,List.foldr_cons,Hermitian.bar_bar] at ih ⊢
    rw [ih]
    grind

theorem swap_ppt {ρ : State A B K} (h : IsPPT ρ) : IsPPT (swap ρ) := by
  obtain ⟨⟨I,G,X,hX⟩,⟨J,L,Y,hY⟩⟩ := h
  refine ⟨⟨I,G,fun i => X i.swap,fun _ _ => hX _ _⟩,
    ⟨J,L,fun i t => bar (Y i.swap t), ?_⟩⟩
  intro i j
  rw [ip_conjugate,hY]
  rfl

def localMap (F : Frame A) (G : Frame B) (H : C → A → K) (L : D → B → K)
    (ρ : State A B K) : State C D K :=
  swap (act G L (swap (act F H ρ)))

theorem local_ppt (F : Frame A) (G : Frame B) (H : C → A → K) (L : D → B → K)
    {ρ : State A B K} (h : IsPPT ρ) : IsPPT (localMap F G H L ρ) :=
  swap_ppt (act_ppt _ _ (swap_ppt (act_ppt _ _ h)))

theorem local_schmidt {r : Nat} (F : Frame A) (G : Frame B) (H : C → A → K)
    (L : D → B → K) {ρ : State A B K} (h : SchmidtLE r ρ) :
    SchmidtLE r (localMap F G H L ρ) :=
  swap_schmidt (act_schmidt _ _ (swap_schmidt (act_schmidt _ _ h)))

/-- The basis of the compression may depend on the input. The equations
for the inverse map are required only on that input. -/
theorem five_with_basis {ρ : State (Fin 5) (Fin 5) K} (h : IsPPT ρ)
    (H : A5 → Fin 5 → K) (L : B5 → Fin 5 → K)
    (G : Fin 5 → A5 → K) (J : Fin 5 → B5 → K)
    (recover : localMap (Frame.bool.sum (Frame.fin 3)) (Frame.fin 3).opt.opt G J
      (localMap (Frame.fin 5) (Frame.fin 5) H L ρ) = ρ)
    {T : State Bool (Option (Fin 3)) K} {U : State Bool (Fin 3) K}
    (e : Elimination (restrictLeft (localMap (Frame.fin 5) (Frame.fin 5) H L ρ) Sum.inl) T)
    (f : Elimination T U)
    (low : ∀ τ : State Bool (Fin 3) K, IsPPT τ → Separable τ) :
    SchmidtLE 4 ρ := by
  have hc := five_of_eliminations (local_ppt _ _ _ _ h) e f low
  exact recover ▸ (local_schmidt (Frame.bool.sum (Frame.fin 3)) (Frame.fin 3).opt.opt G J hc)

/-- Coordinate relabeling on the first subsystem preserves every rank bound. -/
theorem restrict_schmidt {r : Nat} {ρ : State A B K} (p : C → A)
    (h : SchmidtLE r ρ) : SchmidtLE r (restrictLeft ρ p) := by
  obtain ⟨I,F,X,hX,hx⟩ := h
  refine ⟨I,F,fun i => X (p i.1,i.2),fun _ _ => hX _ _,?_⟩
  intro t
  obtain ⟨a,b,hab⟩ := hx t
  exact ⟨fun u i => a u (p i),b,fun i j => hab (p i) j⟩

theorem sep_schmidt {ρ : State A B K} (h : Separable ρ) : SchmidtLE 1 ρ := by
  obtain ⟨I,F,X,hX,hx⟩ := h
  refine ⟨I,F,X,hX,?_⟩
  intro t
  obtain ⟨a,b,hab⟩ := hx t
  refine ⟨fun _ => a,fun _ => b,?_⟩
  intro i j
  simp only [sigma, Semiring.add_zero]
  exact hab i j

/-- Specializing a rectangular 2-by-2 criterion to square coordinates. -/
theorem two_of_low {ρ : State (Fin 2) (Fin 2) K} (h : IsPPT ρ)
    (low : ∀ τ : State Bool (Fin 2) K, IsPPT τ → Separable τ) : SchmidtLE 1 ρ := by
  let p : Bool → Fin 2 := fun i => if i then 1 else 0
  let q : Fin 2 → Bool := fun i => i.val == 1
  have inv : ∀ i, p (q i) = i := by unfold p q; decide
  have hs := restrict_schmidt q (sep_schmidt (low _ (restrict_ppt h p)))
  have he : restrictLeft (restrictLeft ρ p) q = ρ := by
    funext a b; simp only [restrictLeft,inv]
  exact he ▸ hs

/-- A square 3-by-3 instance reduces to a 2-by-3 input. -/
theorem three_of_low {ρ : State (Fin 3) (Fin 3) K} (h : IsPPT ρ)
    (low : ∀ τ : State Bool (Fin 3) K, IsPPT τ → Separable τ) : SchmidtLE 2 ρ := by
  let p : Sum Bool (Fin 1) → Fin 3 :=
    Sum.elim (fun i => if i then 1 else 0) (fun _ => 2)
  let q : Fin 3 → Sum Bool (Fin 1) :=
    fun i => if i.val = 2 then .inr 0 else .inl (i.val == 1)
  have inv : ∀ i, p (q i) = i := by unfold p q; decide
  have h' := restrict_ppt h p
  have hc := schmidt_lift (Frame.bool.prod (Frame.fin 3)) h'.1
    (low _ (restrict_ppt h' Sum.inl))
  have he : restrictLeft (restrictLeft ρ p) q = ρ := by
    funext a b; simp only [restrictLeft,inv]
  exact he ▸ restrict_schmidt q hc

end PPT

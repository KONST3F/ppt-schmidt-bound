import PPT.Basis

/-!
# Swap and trace identities

For a fixed frame F, multiplication and trace are the corresponding finite
sums. In the applications F lists each basis element once. No diagonalizability,
positivity, scalar ordering, or choice of an orthonormal eigenbasis is used.
-/

namespace PPT.Trace
open Lean.Grind
variable {K : Type} [Field K]
variable {A B C D I J : Type}

abbrev Mat (A K : Type) := A → A → K

def tr (F : Frame A) (X : Mat A K) : K := total F.items (fun i => X i i)

def mul (F : Frame A) (X : B → A → K) (Y : A → C → K) : B → C → K :=
  fun i j => total F.items (fun k => X i k * Y k j)

def terms (s : List I) (X : I → Mat A K) : Mat A K :=
  fun i j => total s (fun k => X k i j)

def tensor (X Y : Mat A K) : Mat (A × A) K :=
  fun i j => X i.1 j.1 * Y i.2 j.2

/-- Right multiplication by the swap. -/
def flip (X : Mat (A × A) K) : Mat (A × A) K :=
  fun i j => X i j.swap

theorem total_append (s t : List I) (f : I → K) :
    total (s++t) f = total s f + total t f := by
  induction s with
  | nil => change total t f = 0 + total t f; grind
  | cons i s ih =>
    change f i + total (s++t) f = f i + total s f + total t f
    grind

theorem total_map (s : List I) (u : I → J) (f : J → K) :
    total (s.map u) f = total s (fun i => f (u i)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [total,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih]

theorem total_prod (F : Frame A) (G : Frame B) (f : A × B → K) :
    total (F.prod G).items f =
      total F.items (fun i => total G.items (fun j => f (i,j))) := by
  change total (F.items.flatMap (fun i => G.items.map (fun j => (i,j)))) f = _
  induction F.items with
  | nil => rfl
  | cons i s ih => rw [List.flatMap_cons, total_append, total_map, ih]; rfl

theorem tr_cycle_rect (F : Frame A) (G : Frame B) (X : A → B → K) (Y : B → A → K) :
    tr F (mul G X Y) = tr G (mul F Y X) := by
  unfold tr mul
  rw [total_swap F.items G.items (fun i j => X i j * Y j i)]
  apply congrArg (total _)
  funext j
  apply congrArg (total _)
  funext i
  grind

theorem tr_cycle (F : Frame A) (X Y : Mat A K) :
    tr F (mul F X Y) = tr F (mul F Y X) :=
  tr_cycle_rect F F X Y

theorem mul_assoc_rect (F : Frame A) (G : Frame B)
    (X : C → B → K) (Y : B → A → K) (Z : A → D → K) :
    mul F (mul G X Y) Z = mul G X (mul F Y Z) := by
  funext i j
  simp only [mul,← total_left,← total_right,Semiring.mul_assoc]
  rw [total_swap F.items G.items (fun l k => X i k * (Y k l * Z l j))]

theorem mul_assoc (F : Frame A) (X Y Z : Mat A K) :
    mul F (mul F X Y) Z = mul F X (mul F Y Z) :=
  mul_assoc_rect F F X Y Z

theorem tr_terms (F : Frame A) (s : List I) (X : I → Mat A K) :
    tr F (terms s X) = total s (fun i => tr F (X i)) :=
  total_swap F.items s (fun k i => X i k k)

theorem mul_terms_left (F : Frame A) (s : List I) (X : I → Mat A K) (Y : Mat A K) :
    mul F (terms s X) Y = terms s (fun i => mul F (X i) Y) := by
  funext i j
  simp only [terms,mul,← total_right]
  exact total_swap F.items s (fun k u => X u i k * Y k j)

theorem mul_terms_right (F : Frame A) (s : List I) (X : Mat A K) (Y : I → Mat A K) :
    mul F X (terms s Y) = terms s (fun i => mul F X (Y i)) := by
  funext i j
  simp only [terms,mul,← total_left]
  exact total_swap F.items s (fun k u => X i k * Y u k j)

theorem trace_square (F : Frame A) (s : List I) (X : I → Mat A K) :
    tr F (mul F (terms s X) (terms s X)) =
      total s (fun i => total s (fun j => tr F (mul F (X i) (X j)))) := by
  rw [mul_terms_left,tr_terms]
  simp only [mul_terms_right,tr_terms]

theorem tr_tensor (F : Frame A) (X Y : Mat A K) :
    tr (F.prod F) (tensor X Y) = tr F X * tr F Y := by
  unfold tr tensor
  rw [total_prod]
  simp only [total_left,total_right]

theorem totals_product (s : List A) (f g : A → K) :
    total s f * total s g = total s (fun i => total s (fun j => f i * g j)) := by
  rw [← total_right]
  simp only [total_left]

theorem mul_tensor (F : Frame A) (X Y Z W : Mat A K) :
    mul (F.prod F) (tensor X Y) (tensor Z W) = tensor (mul F X Z) (mul F Y W) := by
  funext i j
  unfold mul tensor
  rw [total_prod]
  rw [totals_product]
  apply congrArg (total _)
  funext u
  apply congrArg (total _)
  funext v
  grind

theorem mul_exchange (F : Frame A) (X Y Z W : Mat A K) :
    mul (F.prod F) (flip (tensor X Y)) (flip (tensor Z W)) =
      tensor (mul F X W) (mul F Y Z) := by
  funext i j
  unfold mul tensor flip
  rw [total_prod]
  change total F.items (fun u => total F.items
    (fun v => X i.1 v * Y i.2 u * (Z u j.2 * W v j.1))) = _
  rw [total_swap F.items F.items (fun u v => X i.1 v * Y i.2 u * (Z u j.2 * W v j.1))]
  rw [totals_product]
  apply congrArg (total _)
  funext u
  apply congrArg (total _)
  funext v
  grind

variable [Hermitian K]

def adj (X : A → B → K) : B → A → K := fun i j => bar (X j i)

def sq (x : K) := x * bar x

def hsSquare (F : Frame A) (X : Mat A K) := tr F (mul F X (adj X))

theorem hs_entrywise (F : Frame A) (X : Mat A K) :
    hsSquare F X = total F.items (fun i => total F.items (fun j => sq (X i j))) := rfl

theorem tr_adj (F : Frame A) (X : Mat A K) : tr F (adj X) = bar (tr F X) :=
  (total_bar _ _).symm

theorem adj_adj (X : A → B → K) : adj (adj X) = X := by
  funext i j
  exact Hermitian.bar_bar _

theorem adj_mul (F : Frame A) (X : B → A → K) (Y : A → C → K) :
    adj (mul F X Y) = mul F (adj Y) (adj X) := by
  funext i j
  simp only [adj,mul,total_bar,Hermitian.bar_mul]
  apply congrArg (total _)
  funext k
  grind

/-- Tensor-square pencil from equation (2). -/
def pencil (s : List I) (X : I → Mat A K) : Mat (A × A) K :=
  terms s (fun i => tensor (X i) (adj (X i)))

theorem pencil_trace (F : Frame A) (s : List I) (X : I → Mat A K) :
    tr (F.prod F) (pencil s X) = total s (fun i => sq (tr F (X i))) := by
  unfold pencil
  rw [tr_terms]
  simp only [tr_tensor,tr_adj,sq]

theorem pencil_square (F : Frame A) (s : List I) (X : I → Mat A K) :
    tr (F.prod F) (mul (F.prod F) (pencil s X) (pencil s X)) =
      total s (fun i => total s (fun j => sq (tr F (mul F (X i) (X j))))) := by
  unfold pencil
  rw [trace_square]
  simp only [mul_tensor,tr_tensor,← adj_mul,tr_adj,sq]
  apply congrArg (total _)
  funext i
  apply congrArg (total _)
  funext j
  rw [tr_cycle F (X j) (X i)]

/-- Transpose of the second factor in the Gram ensemble. -/
def transposed (s : List I) (X : I → Mat A K) : Mat (A × A) K :=
  fun u v => total s (fun i => X i u.1 v.2 * bar (X i v.1 u.2))

theorem swap_identity (s : List I) (X : I → Mat A K) :
    transposed s X = flip (pencil s X) := rfl

/-- The resolvent exchange matrix. -/
def exchange (R : Mat A K) := flip (tensor (adj R) R)

theorem exchange_hermitian (R : Mat A K) : adj (exchange R) = exchange R := by
  funext i j
  simp only [adj,exchange,flip,tensor,Prod.fst_swap,Prod.snd_swap,
    Hermitian.bar_mul,Hermitian.bar_bar]
  grind

theorem ensemble_exchange (F : Frame A) (s : List I) (X : I → Mat A K) (R : Mat A K) :
    mul (F.prod F) (transposed s X) (exchange R) =
      terms s (fun i => tensor (mul F (X i) R) (adj (mul F R (X i)))) := by
  change mul (F.prod F) (terms s (fun i => flip (tensor (X i) (adj (X i)))))
     (flip (tensor (adj R) R)) = _
  rw [mul_terms_left]
  simp only [mul_exchange,adj_mul]

/-- First trace identity of equation (5). -/
theorem first_resolvent_trace (F : Frame A) (s : List I) (X : I → Mat A K) (R : Mat A K) :
    tr (F.prod F) (mul (F.prod F) (transposed s X) (exchange R)) =
      total s (fun i => sq (tr F (mul F (X i) R))) := by
  rw [ensemble_exchange,tr_terms]
  simp only [tr_tensor,tr_adj,sq]
  apply congrArg (total _)
  funext i
  rw [tr_cycle F R (X i)]

theorem square_exchange (F : Frame A) (s : List I) (X : I → Mat A K) (R : Mat A K) :
    let M := mul (F.prod F) (transposed s X) (exchange R)
    tr (F.prod F) (mul (F.prod F) M M) =
      total s (fun i => total s (fun j =>
        sq (tr F (mul F (mul F (X i) R) (mul F (X j) R))))) := by
  dsimp only
  rw [ensemble_exchange, trace_square]
  simp only [mul_tensor,tr_tensor,← adj_mul,tr_adj,sq]
  apply congrArg (total _)
  funext i
  apply congrArg (total _)
  funext j
  rw [← mul_assoc F (mul F R (X j)) R (X i),
    tr_cycle F (mul F (mul F R (X j)) R) (X i)]
  simp only [mul_assoc]

theorem sandwich (F : Frame A) (G : Frame J) (B : A → J → K) (S : Mat A K)
    (h : adj S = S) :
    hsSquare G (mul F (adj B) (mul F S B)) =
      tr F (mul F (mul F (mul G B (adj B)) S) (mul F (mul G B (adj B)) S)) := by
  unfold hsSquare
  rw [adj_mul,adj_mul,adj_adj,h]
  simp only [mul_assoc_rect]
  rw [tr_cycle_rect G F (adj B)]
  simp only [mul_assoc_rect]
  rw [tr_cycle F S]
  simp only [mul_assoc_rect]

/-- Second identity of equation (5). Any square Gram factor B with
P = B B† works; in particular this applies to the positive square root. -/
theorem second_resolvent_trace (F : Frame A) (s : List I) (X : I → Mat A K)
    (R : Mat A K) (B : Mat (A × A) K)
    (hB : mul (F.prod F) B (adj B) = transposed s X) :
    hsSquare (F.prod F) (mul (F.prod F) (adj B) (mul (F.prod F) (exchange R) B)) =
      total s (fun i => total s (fun j =>
        sq (tr F (mul F (mul F (X i) R) (mul F (X j) R))))) := by
  rw [sandwich _ _ _ _ (exchange_hermitian R), hB]
  exact square_exchange F s X R

/-- Ensemble before transposition. -/
def density (s : List I) (X : I → Mat A K) : State A A K :=
  fun i j => total s (fun t => X t i.1 i.2 * bar (X t j.1 j.2))

/-- The two partial-transposition conventions differ by full transpose.
The Gram factor may have any finite width. -/
theorem ppt_factor (s : List I) (X : I → Mat A K) (h : IsPPT (density s X)) :
    ∃ (J : Type) (G : Frame J) (B : A × A → J → K), mul G B (adj B) = transposed s X := by
  obtain ⟨J,G,B,hB⟩ := h.2
  refine ⟨J,G,fun i j => bar (B i j),?_⟩
  funext u v
  change ip G.items (fun j => bar (B u j)) (fun j => bar (B v j)) =
    transposed s X u v
  rw [ip_conjugate,hB]
  rfl

/-- Both identities together, with the factor obtained from PPT and no
assumption of a square root or of an invertible state. -/
theorem ppt_resolvent (F : Frame A) (s : List I) (X : I → Mat A K)
    (h : IsPPT (density s X)) :
    ∃ (J : Type) (G : Frame J) (B : A × A → J → K),
      mul G B (adj B) = transposed s X ∧ ∀ R : Mat A K,
        tr (F.prod F) (mul (F.prod F) (transposed s X) (exchange R)) =
          total s (fun i => sq (tr F (mul F (X i) R))) ∧
        hsSquare G (mul (F.prod F) (adj B) (mul (F.prod F) (exchange R) B)) =
          total s (fun i => total s (fun j =>
            sq (tr F (mul F (mul F (X i) R) (mul F (X j) R))))) := by
  obtain ⟨J,G,B,hB⟩ := ppt_factor s X h
  refine ⟨J,G,B,hB,fun R => ⟨first_resolvent_trace F s X R,?_⟩⟩
  rw [sandwich _ _ _ _ (exchange_hermitian R), hB]
  exact square_exchange F s X R

end PPT.Trace

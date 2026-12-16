import PPT.Inertia

/-!
# Congruences and inertia of the swap

The swap quadratic form splits into its diagonal coordinates and one
positive and one negative square for each unordered pair. This bounds
the dimensions of definite families after every congruence, even a
rectangular one. Exact inertia follows when the dimensions of the
supplied positive and negative families add up to the ambient square.
Existence of a diagonalization over the complex numbers is separate.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular
variable {K : Type} [Field K] {A I J : Type} {n m : Nat}

def ident (n : Nat) (K : Type) [Field K] := tensor (eye n K) (eye n K)

def swapMat (n : Nat) (K : Type) [Field K] := Trace.flip (ident n K)

theorem symm_ident (u v : Pair n) : ident n K u v = ident n K v u := by
  unfold ident tensor eye
  grind

theorem symm_swap (u v : Pair n) : swapMat n K u v = swapMat n K v u := by
  simp only [swapMat,Trace.flip,ident,tensor,eye,Prod.fst_swap,Prod.snd_swap]
  grind

theorem ident_apply (i : Pair n) (x : Pair n → K) :
    total (frame n).items (fun j => ident n K i j * x j) = x i := by
  unfold frame ident tensor
  rw [total_prod]
  change total (List.finRange n) (fun u =>
    total (List.finRange n) (fun v => eye n K i.1 u * eye n K i.2 v * x (u,v))) = _
  simp only [Semiring.mul_assoc,total_left,← sigma_total,eye,sigma_delta]

theorem swap_apply (i : Pair n) (x : Pair n → K) :
    total (frame n).items (fun j => swapMat n K i j * x j) = x i.swap := by
  rw [← ident_apply i.swap x]
  apply congrArg (total _)
  funext j
  simp only [swapMat,Trace.flip,ident,tensor,Prod.fst_swap,Prod.snd_swap]
  grind

theorem swap_left (X : Pair n → A → K) :
    mul (frame n) (swapMat n K) X = fun i j => X i.swap j := by
  funext i j
  exact swap_apply i (fun k => X k j)

theorem swap_right (X : Mat (Pair n) K) :
    mul (frame n) X (swapMat n K) = Trace.flip X := by
  funext i j
  unfold mul Trace.flip
  rw [← swap_apply j (X i)]
  apply congrArg (total _)
  funext k
  rw [symm_swap]
  grind

theorem swap_square (n : Nat) (K : Type) [Field K] :
    mul (frame n) (swapMat n K) (swapMat n K) = ident n K := by
  rw [swap_right]
  rfl

variable [Hermitian K]

theorem adj_eye (n : Nat) (K : Type) [Field K] [Hermitian K] :
    adj (eye n K) = eye n K := by
  funext i j
  by_cases h : i = j <;> simp [eye,adj,h,Ne.symm]

theorem adj_swap (n : Nat) (K : Type) [Field K] [Hermitian K] :
    adj (swapMat n K) = swapMat n K := by
  have h := exchange_hermitian (eye n K)
  unfold exchange at h
  rw [adj_eye] at h
  exact h

theorem leading_swap (F : Frame I) (X : I → Matrix n K) :
    mul (frame n) (transposed F.opt.items (attach (eye n K) X)) (swapMat n K) =
      fun i j => ident n K i j + pencil F.items X i j := by
  rw [swap_right,swap_identity]
  change pencil F.opt.items (attach (eye n K) X) = _
  funext i j
  change tensor (eye n K) (adj (eye n K)) i j +
    total (F.items.map some)
      (fun k => tensor (attach (eye n K) X k) (adj (attach (eye n K) X k)) i j) = _
  rw [adj_eye,total_map]
  rfl

/-- Hermitian representative associated with a Gram factor of the
partial transpose. -/
def core (B : Pair n → I → K) :=
  mul (frame n) (adj B) (mul (frame n) (swapMat n K) B)

theorem core_hermitian (B : Pair n → I → K) : adj (core B) = core B := by
  unfold core
  rw [adj_mul,adj_mul,adj_adj,adj_swap,mul_assoc_rect]

theorem core_intertwines (F : Frame I) (X : I → Matrix n K) (G : Frame J)
    (B : Pair n → J → K)
    (hB : mul G B (adj B) = transposed F.opt.items (attach (eye n K) X)) :
    mul (frame n) (fun i j => ident n K i j + pencil F.items X i j) B =
      mul G B (core B) := by
  rw [← leading_swap,← hB,mul_assoc_rect,mul_assoc_rect]
  rfl

def vector (F : Frame I) (B : J → I → K) (x : I → K) (j : J) :=
  total F.items (fun i => B j i * x i)

def value (F : Frame I) (M : Mat I K) (x : I → K) := ip F.items (vector F M x) x

omit [Hermitian K] in
theorem vector_mul (F : Frame I) (G : Frame J) (B : A → I → K) (C : I → J → K) (x : J → K) :
    vector G (mul F B C) x = vector F B (vector G C x) := by
  funext i
  exact congrFun (congrFun (mul_assoc_rect G F B C (fun j (_ : Unit) => x j)) i) ()

omit [Hermitian K] in
theorem vector_columns (F : Frame I) (B : J → I → K) (U : I → Fin m → K) (v : Fin m → K) :
    vector F B (columns U v) = columns (mul F B U) v := by
  funext i
  exact (columns_mul F B U v i).symm

theorem adjoint_pairing (F : Frame I) (G : Frame J) (B : I → J → K) (y : I → K) (x : J → K) :
    ip G.items (vector F (adj B) y) x = ip F.items y (vector G B x) := by
  change total G.items (fun j => total F.items (fun i => bar (B i j) * y i) * bar (x j)) =
    total F.items (fun i => y i * bar (total G.items (fun j => B i j * x j)))
  simp only [← total_right,total_bar,Hermitian.bar_mul,← total_left]
  rw [total_swap G.items F.items (fun j i => bar (B i j) * y i * bar (x j))]
  apply congrArg (total _)
  funext i
  apply congrArg (total _)
  funext j
  grind

theorem pullback (F : Frame I) (G : Frame J) (B : I → J → K) (S : Mat I K) (x : J → K) :
    value G (mul F (adj B) (mul F S B)) x = value F S (vector G B x) := by
  unfold value
  rw [vector_mul,vector_mul,adjoint_pairing]

theorem swap_value (x : Pair n → K) :
    value (frame n) (swapMat n K) x =
      total (frame n).items (fun i => x i.swap * bar (x i)) := by
  have h : vector (frame n) (swapMat n K) x = fun i => x i.swap := by
    funext i; exact swap_apply i x
  rw [value,h]
  rfl

def diagonalEnergy (x : Pair n → K) := total (List.finRange n) (fun i => sq (x (i,i)))

def evenEnergy (x : Pair n → K) := total (pairs n) (fun i => sq (x i + x i.swap))

def oddEnergy (x : Pair n → K) := total (pairs n) (fun i => sq (x i - x i.swap))

/-- The diagonal carries weight two. Each unordered pair contributes
one symmetric and one antisymmetric coordinate, with opposite signs. -/
theorem signed_squares (x : Pair n → K) :
    2 * value (frame n) (swapMat n K) x =
      2 * diagonalEnergy x + evenEnergy x - oddEnergy x := by
  rw [swap_value,split_sum]
  have h : 2 * total (pairs n) (fun i => x i.swap * bar (x i) + x i * bar (x i.swap)) =
      evenEnergy x - oddEnergy x := by
    rw [← total_left,evenEnergy,oddEnergy,← total_sub]
    apply congrArg (total _)
    funext i
    simp only [sq,Hermitian.bar_add,bar_sub]
    grind
  change 2 * (diagonalEnergy x + total (pairs n) (fun i =>
    x i.swap * bar (x i) + x i * bar (x i.swap))) = _
  grind

theorem core_squares (G : Frame I) (B : Pair n → I → K) (x : I → K) :
    2 * value G (core B) x =
      2 * diagonalEnergy (vector G B x) + evenEnergy (vector G B x) -
        oddEnergy (vector G B x) := by
  rw [core,pullback,signed_squares]

def Definite (F : Frame I) (M : Mat I K) (U : I → Fin m → K) : Prop :=
  ∀ v : Fin m → K, (∃ i, v i ≠ 0) →
    Hermitian.cone (value F M (columns U v)) ∧ value F M (columns U v) ≠ 0

def Negative (F : Frame I) (M : Mat I K) (U : I → Fin m → K) : Prop :=
  ∀ v : Fin m → K, (∃ i, v i ≠ 0) →
    Hermitian.cone (-value F M (columns U v)) ∧ value F M (columns U v) ≠ 0

theorem signs_incompatible (a b : K) (ha : Hermitian.cone a) (hb : Hermitian.cone b)
    (h : 2*a + b = 0) : a = 0 := by
  apply Hermitian.pointed a (a+b) ha (Hermitian.cone_add _ _ ha hb)
  grind

theorem square_sum_nonnegative (s : List A) (f : A → K) :
    Hermitian.cone (total s (fun i => sq (f i))) := ip_cone s f

theorem zero_square_sum (s : List A) (f : A → K) (h : ∀ i ∈ s, f i = 0) :
    total s (fun i => sq (f i)) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change sq (f i) + total s (fun i => sq (f i)) = 0
    rw [h i (by simp),sq_zero,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    grind

def posSlots (n : Nat) : List (Sum (Fin n) (Pair n)) :=
  (List.finRange n).map Sum.inl ++ (pairs n).map Sum.inr

def evenMap (U : Pair n → Fin m → K) : Sum (Fin n) (Pair n) → Fin m → K
  | .inl i => U (i,i)
  | .inr i => fun k => U i k + U i.swap k

def oddMap (U : Pair n → Fin m → K) : Pair n → Fin m → K :=
  fun i k => U i k - U i.swap k

theorem positive_dimension (G : Frame I) (B : Pair n → I → K) (U : I → Fin m → K)
    (pos : Definite G (core B) U) : m ≤ n + (pairs n).length := by
  let V := mul G B U
  have count : (posSlots n).length = n + (pairs n).length := by
    simp [posSlots]
  rw [← count]
  apply projection_bound (posSlots n) (evenMap V)
  intro v nz hv
  obtain ⟨hp,hn⟩ := pos v nz
  have e := core_squares G B (columns U v)
  rw [vector_columns] at e
  have d : diagonalEnergy (columns V v) = 0 := by
    apply zero_square_sum
    intro i hi
    exact hv (.inl i) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  have a : evenEnergy (columns V v) = 0 := by
    apply zero_square_sum
    intro i hi
    have q := hv (.inr i) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
    exact (columns_add V (fun i => V i.swap) v i).symm.trans q
  change 2 * value G (core B) (columns U v) = 2 * diagonalEnergy (columns V v) +
      evenEnergy (columns V v) - oddEnergy (columns V v) at e
  rw [d,a] at e
  exact hn (signs_incompatible _ (oddEnergy (columns V v)) hp
    (square_sum_nonnegative (pairs n) (fun i => columns V v i - columns V v i.swap)) (by grind))

theorem negative_dimension (G : Frame I) (B : Pair n → I → K) (U : I → Fin m → K)
    (neg : Negative G (core B) U) : m ≤ (pairs n).length := by
  let V := mul G B U
  apply projection_bound (pairs n) (oddMap V)
  intro v nz hv
  obtain ⟨hp,hn⟩ := neg v nz
  have e := core_squares G B (columns U v)
  rw [vector_columns] at e
  have a : oddEnergy (columns V v) = 0 := by
    apply zero_square_sum
    intro i hi
    exact (columns_sub V (fun i => V i.swap) v i).symm.trans (hv i hi)
  have he : Hermitian.cone (evenEnergy (columns V v)) :=
    square_sum_nonnegative (pairs n) (fun i => columns V v i + columns V v i.swap)
  have hd : Hermitian.cone (diagonalEnergy (columns V v)) :=
    square_sum_nonnegative (List.finRange n) (fun i => columns V v (i,i))
  change 2 * value G (core B) (columns U v) = 2 * diagonalEnergy (columns V v) +
      evenEnergy (columns V v) - oddEnergy (columns V v) at e
  rw [a] at e
  have z := signs_incompatible _ _ hp
    (Hermitian.cone_add _ _ (Hermitian.cone_add _ _ hd hd) he) (by grind)
  exact hn (by grind)

theorem exact_dimensions {p q : Nat} (G : Frame I) (B : Pair n → I → K)
    (U : I → Fin p → K) (V : I → Fin q → K)
    (pos : Definite G (core B) U) (neg : Negative G (core B) V)
    (all : p + q = n * n) :
    2*p = n*(n+1) ∧ 2*q = n*(n-1) := by
  have := positive_dimension G B U pos
  have := negative_dimension G B V neg
  have := lengths n
  have := pair_lengths n
  omega

def diag (z : Fin m → K) : Matrix m K := fun i j => if i = j then z i else 0

def minus (X : Mat I K) : Mat I K := fun i j => -X i j

omit [Hermitian K] in
theorem vector_fin (U : I → Fin m → K) (v : Fin m → K) :
    vector (Frame.fin m) U v = columns U v := by
  funext i
  exact (sigma_total (fun j => U i j * v j)).symm

omit [Hermitian K] in
theorem vector_diag (z v : Fin m → K) :
    vector (Frame.fin m) (diag z) v = fun i => z i * v i := by
  funext i
  change total (List.finRange m) (fun j => (if i = j then z i else 0) * v j) = _
  rw [← sigma_total,← sigma_delta i (fun j => z i * v j)]
  apply congrArg sigma
  funext j
  grind

theorem value_minus (F : Frame I) (M : Mat I K) (v : I → K) :
    value F (minus M) v = -value F M v := by
  change total F.items (fun i => total F.items (fun j => -M i j * v j) * bar (v i)) =
    -total F.items (fun i => total F.items (fun j => M i j * v j) * bar (v i))
  have dn (s : List I) (f : I → K) :
      total s (fun i => -f i) = -total s f := by
    induction s with
    | nil => change (0:K) = -0; grind
    | cons i s ih => change -f i + total s (fun i => -f i) = -(f i + total s f); grind
  have nm (x y : K) : -x * y = -(x * y) := by grind
  simp only [nm,dn]

theorem positive_diag (z v : Fin m → K) (hz : ∀ i, z i ≠ 0) (nz : ∃ i, v i ≠ 0) :
    Hermitian.cone (value (Frame.fin m) (diag (fun i => sq (z i))) v) ∧
      value (Frame.fin m) (diag (fun i => sq (z i))) v ≠ 0 := by
  let w := fun i => z i * v i
  have h : value (Frame.fin m) (diag (fun i => sq (z i))) v =
      ip (Frame.fin m).items w w := by
    rw [value,vector_diag]
    change total (Frame.fin m).items (fun i => sq (z i) * v i * bar (v i)) =
      total (Frame.fin m).items (fun i => sq (z i * v i))
    apply congrArg (total _)
    funext i
    rw [sq_mul]
    unfold sq
    grind
  rw [h]
  refine ⟨ip_cone _ _,?_⟩
  intro h0
  obtain ⟨i,hi⟩ := nz
  have z0 := congrFun (ip_definite (Frame.fin m) w h0) i
  change z i * v i = 0 at z0
  have := hz i
  grind

/-- Only the two diagonal blocks of the congruence are needed: cross
terms need not be supplied. Over the complex numbers the nonzero
diagonal entries are represented by signed squared moduli. -/
theorem first_inertia {p q : Nat} (G : Frame I) (B : Pair n → I → K)
    (U : I → Fin p → K) (V : I → Fin q → K)
    (a : Fin p → K) (b : Fin q → K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (up : mul G (adj U) (mul G (core B) U) = diag (fun i => sq (a i)))
    (down : mul G (adj V) (mul G (core B) V) = minus (diag (fun i => sq (b i))))
    (all : p + q = n * n) :
    2*p = n*(n+1) ∧ 2*q = n*(n-1) := by
  apply exact_dimensions G B U V _ _ all
  · intro v nz
    rw [← vector_fin,← pullback,up]
    exact positive_diag a v ha nz
  · intro v nz
    rw [← vector_fin,← pullback,down,value_minus]
    obtain ⟨h1,h2⟩ := positive_diag b v hb nz
    exact ⟨by simpa only [show ∀ x : K, - -x = x by intro x; grind] using h1,by grind⟩

/-- Transfer a spectral block of the Hermitian representative to the
possibly nonnormal pencil, without using a square root convention. -/
theorem transfer_block (F : Frame I) (X : I → Matrix n K) (G : Frame J)
    (B : Pair n → J → K)
    (hB : mul G B (adj B) = transposed F.opt.items (attach (eye n K) X))
    (U : J → Fin m → K) (D : Matrix m K)
    (eig : mul G (core B) U = mul (Frame.fin m) U D) :
    mul (frame n) (fun i j => ident n K i j + pencil F.items X i j) (mul G B U) =
      mul (Frame.fin m) (mul G B U) D := by
  rw [← mul_assoc_rect,core_intertwines F X G B hB,mul_assoc_rect,eig,mul_assoc_rect]

theorem orthogonal_block (G : Frame I) (S : Mat I K)
    (U : I → Fin m → K) (D : Matrix m K)
    (o : mul G (adj U) U = eye m K) (eig : mul G S U = mul (Frame.fin m) U D) :
    mul G (adj U) (mul G S U) = D := by
  rw [eig,← mul_assoc_rect,o,eye_left]

/-- In a supplied orthonormal spectral split of the Gram-congruent
swap the positive and negative block sizes are forced. -/
theorem spectral_inertia {p q : Nat} (G : Frame I) (B : Pair n → I → K)
    (U : I → Fin p → K) (V : I → Fin q → K)
    (a : Fin p → K) (b : Fin q → K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hu : mul G (adj U) U = eye p K) (hv : mul G (adj V) V = eye q K)
    (up : mul G (core B) U = mul (Frame.fin p) U (diag (fun i => sq (a i))))
    (down : mul G (core B) V =
       mul (Frame.fin q) V (minus (diag (fun i => sq (b i)))))
    (all : p + q = n * n) :
    2*p = n*(n+1) ∧ 2*q = n*(n-1) :=
  first_inertia G B U V a b ha hb
    (orthogonal_block G _ U _ hu up) (orthogonal_block G _ V _ hv down) all

end PPT.Inertia


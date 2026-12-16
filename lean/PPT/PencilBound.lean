import PPT.Projection

/-!
# A projection proof of the first pencil inequality

The proof never diagonalizes the pencil. Let S = B† F B, where B is a
possibly rectangular Gram factor of the partial transpose. The projector
E fixes the rows of B corresponding to the positive coordinates of F.
Its trace is at most n(n+1)/2; the complement has nonpositive trace.
Expanding the squared norm of S − (1+c)E proves the required moment
bound. All inequalities are witnessed by sums of squared moduli.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [Hermitian K] {A I J : Type} {n : Nat}

/-- The additive monoid of finite sums of squared moduli. -/
inductive Squares : K → Prop where
  | norm (x : K) : Squares (sq x)
  | add {x y : K} : Squares x → Squares y → Squares (x+y)

theorem Squares.zero : Squares (0:K) := by
  rw [← sq_zero]
  exact .norm _

theorem Squares.one : Squares (1:K) := by
  have t := Squares.norm (1:K)
  simpa only [sq,Hermitian.bar_one,Semiring.one_mul] using t

theorem Squares.cone {x : K} (h : Squares x) : Hermitian.cone x := by
  induction h with
  | norm a => exact Hermitian.cone_norm a
  | add _ _ p q => exact Hermitian.cone_add _ _ p q

theorem Squares.real {x : K} (h : Squares x) : bar x = x := by
  induction h with
  | norm a =>
    simp only [sq,Hermitian.bar_mul,Hermitian.bar_bar]
    grind
  | add _ _ p q => rw [Hermitian.bar_add,p,q]

theorem Squares.mul {x y : K} (hx : Squares x) (hy : Squares y) : Squares (x*y) := by
  induction hx with
  | norm a =>
    induction hy with
    | norm b => rw [← sq_mul]; exact .norm _
    | add _ _ p q => rw [Semiring.left_distrib]; exact .add p q
  | add _ _ p q => rw [Semiring.right_distrib]; exact .add p q

theorem Squares.natural (r : Nat) : Squares (r:K) := by
  induction r with
  | zero => rw [Semiring.natCast_zero]; exact .zero
  | succ r ih => rw [Semiring.natCast_succ]; exact .add ih .one

theorem Squares.nat_sub {a b : Nat} (h : b ≤ a) : Squares ((a:K) - (b:K)) := by
  have e := Semiring.natCast_add (α := K) (a-b) b
  rw [Nat.sub_add_cancel h] at e
  rw [show (a:K) - (b:K) = ((a-b:Nat):K) by grind]
  exact .natural _

theorem Squares.sum (s : List A) (f : A → K) (h : ∀ i, Squares (f i)) :
    Squares (total s f) := by
  induction s with
  | nil => exact .zero
  | cons i s ih => exact .add (h i) ih

theorem Squares.hs (G : Frame I) (M : Mat I K) : Squares (hsSquare G M) := by
  rw [hs_entrywise]
  exact .sum _ _ (fun _ => .sum _ _ (fun _ => .norm _))

theorem Squares.inverse {x : K} (h : Squares x) (nz : x ≠ 0) : Squares x⁻¹ := by
  have e := h.mul (.norm x⁻¹)
  unfold sq at e
  rw [bar_inv nz,h.real] at e
  have := Field.mul_inv_cancel nz
  rw [show x * (x⁻¹ * x⁻¹) = x⁻¹ by grind] at e
  exact e

theorem natural_succ_ne_zero (n : Nat) : (n:K)+1 ≠ 0 := by
  intro h
  have h' : (1:K) + (n:K) = 0 := by grind
  exact Field.zero_ne_one
    (Hermitian.pointed _ _ unit_in_cone (Squares.natural n).cone h').symm

theorem coefficient {c : K} (h : c*((n:K)+1) = (n:K)-1) : Squares (1+c) := by
  have nz := natural_succ_ne_zero (K := K) n
  have t := Field.mul_inv_cancel nz
  have e : 1+c = ((n:K)+(n:K)) * ((n:K)+1)⁻¹ := by
    have := congrArg (fun x => x * ((n:K)+1)⁻¹) h
    have := congrArg (fun x => c*x) t
    grind
  rw [e]
  have s := Squares.natural (K := K) n
  exact .mul (.add s s) ((s.add .one).inverse nz)

def sandwichForm (F : Frame A) (S : Mat A K) (B : A → I → K) :=
  mul F (adj B) (mul F S B)

theorem sandwich_diagonal (F : Frame A) (S : Mat A K) (B : A → I → K) (j : I) :
    sandwichForm F S B j j = value F S (fun i => B i j) := by
  change total F.items (fun i => bar (B i j) * mul F S B i j) =
    total F.items (fun i => mul F S B i j * bar (B i j))
  apply congrArg (total _)
  funext i
  grind

/-- Subtracting the row projection from B gives the congruence by its
complement. The formula needs no identity matrix on the frame G. -/
theorem complement (F : Frame A) (G : Frame I) (S : Mat A K) (B : A → I → K)
    (E : Mat I K) (p : Projection G E) :
    tr G (sandwichForm F S (sub B (mul G B E))) =
      tr G (sandwichForm F S B) - tr G (mul G (sandwichForm F S B) E) := by
  have t (M : Mat I K) : tr G (mul G E (mul G M E)) = tr G (mul G E M) := by
    rw [tr_cycle G E,mul_assoc,p.square,tr_cycle]
  unfold sandwichForm
  rw [adj_sub,adj_mul,p.self,mul_sub,mul_assoc_rect,sub_mul,mul_sub,mul_sub,
    tr_sub,tr_sub,tr_sub]
  simp only [mul_assoc_rect]
  rw [← mul_assoc_rect G F S B E,← mul_assoc_rect G F (adj B) (mul F S B) E,t]
  grind

def positiveRows (B : Pair n → I → K) : Sum (Fin n) (Pair n) → I → K
  | .inl i => B (i,i)
  | .inr i => fun k => B i k + B i.swap k

theorem residual_negative (G : Frame I) (B : Pair n → I → K) (E : Mat I K)
    (h : ∀ i ∈ posSlots n, row G (positiveRows B i) E = positiveRows B i) :
    Squares (-(2 * tr G (core (sub B (mul G B E))))) := by
  let W := sub B (mul G B E)
  have he (j : I) : -(2 * core W j j) = oddEnergy (fun i => W i j) := by
    have d : diagonalEnergy (fun i => W i j) = 0 := by
      apply zero_square_sum
      intro i hi
      have q := congrFun (h (.inl i)
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hi,rfl⟩)))) j
      change mul G B E (i,i) j = B (i,i) j at q
      change B (i,i) j - mul G B E (i,i) j = 0
      grind
    have ev : evenEnergy (fun i => W i j) = 0 := by
      apply zero_square_sum
      intro i hi
      have q := h (.inr i) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
      change row G (fun k => B i k + B i.swap k) E = _ at q
      rw [row_add] at q
      have z := congrFun q j
      change mul G B E i j + mul G B E i.swap j = B i j + B i.swap j at z
      unfold W sub
      grind
    change -(2 * sandwichForm (frame n) (swapMat n K) W j j) = _
    rw [sandwich_diagonal,signed_squares,d,ev]
    grind
  have hn : -(2 * tr G (core W)) =
      total G.items (fun j => oddEnergy (fun i => W i j)) := by
    simp only [← he]
    have hn' (x : K) : -(2 * x) = -2 * x := by grind
    simp only [hn',total_left,tr]
  change Squares (-(2 * tr G (core W)))
  rw [hn]
  exact .sum _ _ (fun j => .sum (pairs n) _ (fun _ => .norm _))

theorem shifted_hs (G : Frame I) (S E : Mat I K) (h : adj S = S)
    (p : Projection G E) (a : K) (ha : bar a = a) :
    hsSquare G (sub S (smul a E)) =
      tr G (mul G S S) - 2*a*tr G (mul G S E) + a*a*tr G E := by
  rw [hsSquare,adj_sub,adj_smul,p.self,h,ha,sub_mul,mul_sub,mul_sub]
  rw [tr_sub,tr_sub,tr_sub,mul_smul,smul_mul,smul_mul,mul_smul,p.square]
  simp only [tr_smul]
  rw [tr_cycle G E S]
  grind

/-- A trace inequality from one projection and the sign of the
complement. The scalar a may be any finite sum of squared moduli. -/
theorem projection_bound_trace (G : Frame I) (S E : Mat I K) (h : adj S = S)
    (p : Projection G E) {a : K} (ha : Squares a)
    {r k : Nat} (hr : k ≤ r) (ht : tr G E = (k:K))
    (neg : Squares (-(2 * (tr G S - tr G (mul G S E))))) :
    Squares (tr G (mul G S S) - 2*a*tr G S + a*a*(r:K)) := by
  have d := Squares.hs G (sub S (smul a E))
  rw [shifted_hs G S E h p a ha.real,ht] at d
  have y := (d.add (ha.mul neg)).add (Squares.mul (ha.mul ha) (Squares.nat_sub hr))
  rw [show tr G (mul G S S) - 2*a*tr G S + a*a*(r:K) =
     (tr G (mul G S S) - 2*a*tr G (mul G S E) + a*a*(k:K)
       + a * (-(2 * (tr G S - tr G (mul G S E))))) + a*a*((r:K)-(k:K)) by grind]
  exact y

/-- The trace inequality for a congruence by any finite-width B, not
necessarily square or invertible. No eigenvalue existence is needed. -/
theorem core_bound (G : Frame I) (B : Pair n → I → K) {a : K} (ha : Squares a) :
    Squares (tr G (mul G (core B) (core B)) - 2*a*tr G (core B) +
      a*a*((n+(pairs n).length:Nat):K)) := by
  obtain ⟨E,k,p,hr,ht,hfix⟩ := projection_span G (posSlots n) (positiveRows B)
  have h := residual_negative G B E hfix
  change Squares (-(2 * tr G (sandwichForm (frame n) (swapMat n K) (sub B (mul G B E))))) at h
  rw [complement _ _ _ _ E p] at h
  simp only [posSlots,List.length_append,List.length_map,List.length_finRange] at hr
  exact projection_bound_trace G (core B) E (core_hermitian B) p ha hr ht h

omit [Hermitian K] in
theorem tr_eye (n : Nat) (K : Type) [Field K] : tr (Frame.fin n) (eye n K) = (n:K) := by
  have t (s : List (Fin n)) : total s (fun _ => (1:K)) = (s.length:K) := by
    induction s with
    | nil => exact Semiring.natCast_zero.symm
    | cons i s ih =>
      rw [List.length_cons,Semiring.natCast_succ]
      change (1:K) + total s (fun _ => 1) = _
      grind
  simp only [tr,eye,ite_true,Frame.fin,t,List.length_finRange]

omit [Hermitian K] in
theorem ident_trace (n : Nat) (K : Type) [Field K] :
    tr (frame n) (ident n K) = (n:K)*(n:K) := by
  rw [frame,ident,tr_tensor,tr_eye]

omit [Hermitian K] in
theorem ident_left (M : Mat (Pair n) K) : mul (frame n) (ident n K) M = M := by
  funext i j
  exact ident_apply i (fun k => M k j)

omit [Hermitian K] in
theorem ident_right (M : Mat (Pair n) K) : mul (frame n) M (ident n K) = M := by
  funext i j
  unfold mul
  rw [← ident_apply j (M i)]
  apply congrArg (total _)
  funext k
  rw [symm_ident]
  grind

omit [Hermitian K] in
theorem sum_identity (M : Mat (Pair n) K) :
    tr (frame n) (mul (frame n) (add (ident n K) M) (add (ident n K) M)) =
      (n:K)*(n:K) + 2*tr (frame n) M + tr (frame n) (mul (frame n) M M) := by
  rw [add_mul,mul_add,mul_add,ident_left,ident_left,ident_right]
  simp only [tr_add,ident_trace]
  grind

theorem core_trace (G : Frame I) (B : Pair n → I → K) :
    tr G (core B) = tr (frame n) (mul (frame n) (mul G B (adj B)) (swapMat n K)) := by
  unfold core
  rw [tr_cycle_rect G (frame n),mul_assoc_rect,tr_cycle]

theorem core_square_trace (G : Frame I) (B : Pair n → I → K) :
    let M := mul (frame n) (mul G B (adj B)) (swapMat n K)
    tr G (mul G (core B) (core B)) = tr (frame n) (mul (frame n) M M) := by
  dsimp only
  rw [← sandwich (frame n) G B _ (adj_swap n K)]
  change _ = hsSquare G (core B)
  rw [hsSquare,core_hermitian]

theorem slots_equation {c : K} (hc : c*((n:K)+1) = (n:K)-1) :
    (1+c)*((n+(pairs n).length:Nat):K) = (n:K)*(n:K) := by
  have hn := congrArg (fun u : Nat => (u:K)) (lengths n).2
  simp only [Semiring.natCast_mul,Semiring.natCast_succ,Semiring.natCast_zero] at hn
  have nz : (2:K) ≠ 0 := by
    have := natural_succ_ne_zero (K := K) 1
    rw [Semiring.natCast_one] at this
    grind
  have h := congrArg (fun x => (1+c)*x) hn
  have k := congrArg (fun x => (n:K)*x) hc
  grind

/-- Eliminate both the spectral counts and the spectral moment
hypotheses in the first inertia estimate. -/
theorem first_moment_bound (G : Frame I) (B : Pair n → I → K) (T : Mat (Pair n) K)
    (hB : mul (frame n) (mul G B (adj B)) (swapMat n K) = add (ident n K) T)
    {c : K} (hc : c*((n:K)+1) = (n:K)-1) :
    Squares (tr (frame n) (mul (frame n) T T) -
      ((n:K)*(n:K)*c + 2*c*tr (frame n) T)) := by
  have bound := core_bound G B (coefficient hc)
  rw [core_square_trace,core_trace,hB,sum_identity,tr_add,ident_trace] at bound
  rw [Semiring.mul_assoc (1+c) (1+c),slots_equation hc] at bound
  have f : (n:K)*(n:K) + 2*tr (frame n) T + tr (frame n) (mul (frame n) T T) -
      2*(1+c)*((n:K)*(n:K) + tr (frame n) T) + (1+c)*((n:K)*(n:K)) =
      tr (frame n) (mul (frame n) T T) - ((n:K)*(n:K)*c + 2*c*tr (frame n) T) := by grind
  rw [f] at bound
  exact bound

/-- Equation (2) in the field-and-cone model. The only state assumption
is ordinary PPT of the ensemble with leading identity; strict positivity,
an invertible square root and an eigenvalue list are not needed. -/
theorem ppt_pencil_bound (F : Frame I) (X : I → Matrix n K)
    (ppt : IsPPT (density F.opt.items (attach (eye n K) X)))
    {c : K} (hc : c*((n:K)+1) = (n:K)-1) :
    Squares (total F.items (fun i => total F.items (fun j =>
        sq (tr (Frame.fin n) (mul (Frame.fin n) (X i) (X j))))) -
      ((n:K)*(n:K)*c + 2*c*total F.items (fun i => sq (tr (Frame.fin n) (X i))))) := by
  obtain ⟨J,G,B,hB⟩ := ppt_factor _ _ ppt
  have e : mul (frame n) (mul G B (adj B)) (swapMat n K) =
      add (ident n K) (pencil F.items X) := by rw [hB,leading_swap]; rfl
  have v := first_moment_bound G B _ e hc
  rw [frame,pencil_trace,pencil_square] at v
  exact v

end PPT.Inertia


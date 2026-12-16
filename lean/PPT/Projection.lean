import PPT.SwapForm

/-!
# An orthogonal projector without a spectral theorem

Given a finite list of rows, construct a self-adjoint idempotent fixing
them by adjoining at most one rank-one projector per row. Its trace is a
natural number no larger than the list length. We use reciprocal squared
norms, not chosen square roots.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {A I J L : Type}

def add (X Y : I → J → K) := fun i j => X i j + Y i j
def sub (X Y : I → J → K) := fun i j => X i j - Y i j
def smul (a : K) (X : I → J → K) := fun i j => a * X i j

theorem mul_add (F : Frame I) (X : J → I → K) (Y Z : I → L → K) :
    mul F X (add Y Z) = add (mul F X Y) (mul F X Z) := by
  funext i j
  simp only [mul,add,Semiring.left_distrib,total_add]

theorem add_mul (F : Frame I) (X Y : J → I → K) (Z : I → L → K) :
    mul F (add X Y) Z = add (mul F X Z) (mul F Y Z) := by
  funext i j
  simp only [mul,add,Semiring.right_distrib,total_add]

theorem mul_sub (F : Frame I) (X : J → I → K) (Y Z : I → L → K) :
    mul F X (sub Y Z) = sub (mul F X Y) (mul F X Z) := by
  funext i j
  simp only [mul,sub,← total_sub]
  apply congrArg (total _)
  funext k
  grind

theorem sub_mul (F : Frame I) (X Y : J → I → K) (Z : I → L → K) :
    mul F (sub X Y) Z = sub (mul F X Z) (mul F Y Z) := by
  funext i j
  simp only [mul,sub,← total_sub]
  apply congrArg (total _)
  funext k
  grind

theorem smul_mul (F : Frame I) (a : K) (X : J → I → K) (Z : I → L → K) :
    mul F (smul a X) Z = smul a (mul F X Z) := by
  funext i j
  simp only [mul,smul,Semiring.mul_assoc,total_left]

theorem mul_smul (F : Frame I) (a : K) (X : J → I → K) (Z : I → L → K) :
    mul F X (smul a Z) = smul a (mul F X Z) := by
  funext i j
  simp only [mul,smul,← total_left]
  apply congrArg (total _)
  funext k
  grind

theorem tr_add (F : Frame I) (X Y : Mat I K) :
    tr F (add X Y) = tr F X + tr F Y := total_add _ _ _

theorem tr_sub (F : Frame I) (X Y : Mat I K) :
    tr F (sub X Y) = tr F X - tr F Y := total_sub _ _ _

theorem tr_smul (F : Frame I) (a : K) (X : Mat I K) :
    tr F (smul a X) = a * tr F X := total_left _ _ _

def row (F : Frame I) (x : I → K) (E : Mat I K) (j : I) :=
  total F.items (fun i => x i * E i j)

theorem row_mul (F : Frame I) (x : I → K) (E D : Mat I K) :
    row F (row F x E) D = row F x (mul F E D) := by
  funext j
  exact congrFun (congrFun (mul_assoc_rect F F (fun (_ : Unit) => x) E D) ()) j

theorem row_sub (F : Frame I) (x y : I → K) (E : Mat I K) :
    row F (fun i => x i - y i) E = fun i => row F x E i - row F y E i := by
  funext j
  simp only [row,← total_sub]
  apply congrArg (total _)
  funext k
  grind

theorem row_add (F : Frame I) (x y : I → K) (E : Mat I K) :
    row F (fun i => x i + y i) E = fun i => row F x E i + row F y E i := by
  funext j
  simp only [row,Semiring.right_distrib,total_add]

theorem row_sum (F : Frame I) (x : I → K) (E D : Mat I K) :
    row F x (add E D) = fun i => row F x E i + row F x D i := by
  funext j
  simp only [row,add,Semiring.left_distrib,total_add]

theorem row_zero (F : Frame I) (x : I → K) :
    row F x (fun _ _ => 0) = fun _ => 0 := by
  funext i
  simp only [row,Semiring.mul_zero,total_zero]

variable [Hermitian K]

theorem adj_sub (X Y : I → J → K) : adj (sub X Y) = sub (adj X) (adj Y) := by
  funext i j
  exact bar_sub _ _

theorem adj_add (X Y : I → J → K) : adj (add X Y) = add (adj X) (adj Y) := by
  funext i j
  exact Hermitian.bar_add _ _

theorem adj_smul (a : K) (X : I → J → K) : adj (smul a X) = smul (bar a) (adj X) := by
  funext i j
  exact Hermitian.bar_mul _ _

theorem bar_inv {c : K} (h : c ≠ 0) : bar c⁻¹ = (bar c)⁻¹ := by
  have t := congrArg bar (Field.mul_inv_cancel h)
  rw [Hermitian.bar_mul,Hermitian.bar_one] at t
  have := Field.mul_inv_cancel (bar_ne h)
  grind

def projector (F : Frame I) (x : I → K) : Mat I K :=
  fun i j => (ip F.items x x)⁻¹ * bar (x i) * x j

theorem row_projector (F : Frame I) (x y : I → K) :
    row F y (projector F x) =
      fun j => (ip F.items x x)⁻¹ * ip F.items y x * x j := by
  funext j
  change total F.items (fun i => y i * ((ip F.items x x)⁻¹ * bar (x i) * x j)) =
    (ip F.items x x)⁻¹ * total F.items (fun i => y i * bar (x i)) * x j
  rw [← total_left,← total_right]
  apply congrArg (total _)
  funext i
  grind

theorem projector_fixes (F : Frame I) (x : I → K) (h : ip F.items x x ≠ 0) :
    row F x (projector F x) = x := by
  rw [row_projector,Field.inv_mul_cancel h]
  funext i
  rw [Semiring.one_mul]

theorem projector_trace (F : Frame I) (x : I → K) (h : ip F.items x x ≠ 0) :
    tr F (projector F x) = 1 := by
  rw [← Field.inv_mul_cancel h]
  change total F.items (fun i => (ip F.items x x)⁻¹ * bar (x i) * x i) =
    (ip F.items x x)⁻¹ * total F.items (fun i => x i * bar (x i))
  rw [← total_left]
  apply congrArg (total _)
  funext i
  grind

theorem projector_adj (F : Frame I) (x : I → K) (h : ip F.items x x ≠ 0) :
    adj (projector F x) = projector F x := by
  funext i j
  simp only [adj,projector,Hermitian.bar_mul,bar_inv h,ip_bar,Hermitian.bar_bar]
  grind

theorem projector_product (F : Frame I) (x : I → K) (E : Mat I K) :
    mul F (projector F x) E =
      fun i j => (ip F.items x x)⁻¹ * bar (x i) * row F x E j := by
  funext i j
  simp only [mul,projector,row,Semiring.mul_assoc,total_left]

theorem projector_square (F : Frame I) (x : I → K) (h : ip F.items x x ≠ 0) :
    mul F (projector F x) (projector F x) = projector F x := by
  rw [projector_product,projector_fixes F x h]
  rfl

structure Projection (F : Frame I) (E : Mat I K) : Prop where
  self : adj E = E
  square : mul F E E = E

theorem Projection.orthogonal {F : Frame I} {E : Mat I K} (p : Projection F E)
    (x : I → K) (h : ip F.items x x ≠ 0) (e : row F x E = fun _ => 0) :
    mul F (projector F x) E = (fun _ _ => 0) ∧
    mul F E (projector F x) = (fun _ _ => 0) := by
  have t : mul F (projector F x) E = (fun _ _ => 0) := by
    rw [projector_product,e]
    funext i j
    rw [Semiring.mul_zero]
  have u := congrArg adj t
  rw [adj_mul,p.self,projector_adj F x h] at u
  refine ⟨t,?_⟩
  rw [u]
  funext i j
  exact Hermitian.bar_zero

theorem Projection.grow {F : Frame I} {E : Mat I K} (p : Projection F E)
    (x : I → K) (h : ip F.items x x ≠ 0) (e : row F x E = fun _ => 0) :
    Projection F (add E (projector F x)) ∧
    tr F (add E (projector F x)) = tr F E + 1 ∧
    (∀ y : I → K, row F y E = y → row F y (add E (projector F x)) = y) ∧
    row F x (add E (projector F x)) = x := by
  obtain ⟨he,hp⟩ := p.orthogonal x h e
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [adj_add,p.self,projector_adj F x h]
  · rw [add_mul,mul_add,mul_add,p.square,he,hp,projector_square F x h]
    funext i j
    unfold add
    grind
  · rw [tr_add,projector_trace F x h]
  · intro y hy
    have q := row_mul F y E (projector F x)
    rw [hp,hy,row_zero] at q
    rw [row_sum,hy,q]
    funext i
    grind
  · rw [row_sum,e,projector_fixes F x h]
    funext i
    grind

theorem Projection.adjoin {F : Frame I} {E : Mat I K} (p : Projection F E)
    (u : I → K) :
    ∃ D : Mat I K, Projection F D ∧ (tr F D = tr F E ∨ tr F D = tr F E + 1) ∧
    (∀ y : I → K, row F y E = y → row F y D = y) ∧ row F u D = u := by
  let x := fun i => u i - row F u E i
  have e : row F x E = fun _ => 0 := by
    unfold x
    rw [row_sub,row_mul,p.square]
    funext i
    grind
  by_cases h : ip F.items x x = 0
  · refine ⟨E,p,.inl rfl,fun _ hy => hy,?_⟩
    funext i
    have t := congrFun (ip_definite F x h) i
    unfold x at t
    grind
  · obtain ⟨p',ht,keep,hx⟩ := p.grow x h e
    refine ⟨_,p',.inr ht,keep,?_⟩
    have q := keep (row F u E) (by rw [row_mul,p.square])
    unfold x at hx
    rw [row_sub,q] at hx
    funext i
    have := congrFun hx i
    grind

/-- For any list of test rows, the projector's trace is bounded by the
number of tests. No linear independence is required. -/
theorem projection_span (F : Frame I) (s : List A) (M : A → I → K) :
    ∃ (E : Mat I K) (k : Nat), Projection F E ∧ k ≤ s.length ∧ tr F E = (k:K) ∧
      ∀ a ∈ s, row F (M a) E = M a := by
  induction s with
  | nil =>
    refine ⟨fun _ _ => 0,0,⟨?_,?_⟩,by simp,?_,by simp⟩
    · funext i j
      exact Hermitian.bar_zero
    · funext i j
      simp only [mul,Semiring.zero_mul,total_zero]
    · simp only [tr,total_zero,Semiring.natCast_zero]
  | cons a s ih =>
    obtain ⟨E,k,p,hle,he,fixes⟩ := ih
    obtain ⟨D,p',htr,keep,ha⟩ := p.adjoin (M a)
    have hfix : ∀ i ∈ a :: s, row F (M i) D = M i := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hin
      · exact ha
      · exact keep _ (fixes i hin)
    rcases htr with h | h
    · exact ⟨D,k,p',by simp; omega,h.trans he,hfix⟩
    · exact ⟨D,k+1,p',by simp; omega,by rw [h,he,Semiring.natCast_succ],hfix⟩

end PPT.Inertia


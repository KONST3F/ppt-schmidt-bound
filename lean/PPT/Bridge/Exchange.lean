import PPT.Trace

/-!
# Congruence of the averaged exchange

The algebra is valid over an abstract involutive field. We formalize the
passage from a **supplied** common diagonalized resolvent to the fixed
congruence for its exchange average. We do not construct the inverse
resolvent, diagonalization, or angular integration in this file.
-/

namespace PPT.Bridge.Exchange

open Lean.Grind PPT PPT.Trace

variable {K A Θ : Type} [Field K]

section Pointwise

variable [Hermitian K]

private theorem tensor_adj (X Y : Mat A K) :
    adj (tensor X Y) = tensor (adj X) (adj Y) := by
  funext i j
  simp only [adj, tensor, Hermitian.bar_mul]

omit [Hermitian K] in
private theorem flip_mul_right (F : Frame A) (M N : Mat (A × A) K) :
    Trace.flip (mul (F.prod F) M N) = mul (F.prod F) M (Trace.flip N) := rfl

omit [Hermitian K] in
private theorem flip_mul_left (F : Frame A) (M : Mat (A × A) K) (X Y : Mat A K) :
    mul (F.prod F) (Trace.flip M) (tensor X Y) =
      Trace.flip (mul (F.prod F) M (tensor Y X)) := by
  funext i j
  simp only [mul, Trace.flip, tensor, total_prod, Prod.fst_swap, Prod.snd_swap]
  change (PPT.total F.items (fun u => PPT.total F.items (fun v =>
    M i (v,u) * (X u j.1 * Y v j.2)))) = _
  rw [PPT.total_swap F.items F.items
    (fun u v => M i (v,u) * (X u j.1 * Y v j.2))]
  apply congrArg (PPT.total _)
  funext u
  apply congrArg (PPT.total _)
  funext v
  grind

/-- An arbitrary similarity presentation gives the same congruence
factor for every resolvent; inverseness of W and V is not needed here. -/
theorem pointwise_congruence (F : Frame A) (V W D : Mat A K) :
    exchange (mul F V (mul F D W)) =
      mul (F.prod F) (tensor (adj W) V)
        (mul (F.prod F) (exchange D) (adj (tensor (adj W) V))) := by
  rw [tensor_adj, adj_adj]
  unfold exchange
  rw [flip_mul_left, ←flip_mul_right, ←mul_assoc]
  simp only [mul_tensor,adj_mul,mul_assoc]

end Pointwise

/-- These laws hold for angular averaging; no integration theory is used
to prove the commuting identities below. -/
structure Average (Θ K : Type) [Field K] where
  eval : (Θ → K) → K
  zero : eval (fun _ => 0) = 0
  add : ∀ f g, eval (fun θ => f θ + g θ) = eval f + eval g
  scale : ∀ a f, eval (fun θ => a * f θ) = a * eval f

namespace Average

theorem total_comm (E : Average Θ K) {I : Type} (L : List I) (f : Θ → I → K) :
    E.eval (fun θ => PPT.total L (f θ)) =
      PPT.total L (fun i => E.eval (fun θ => f θ i)) := by
  induction L with
  | nil => exact E.zero
  | cons i L ih =>
    change E.eval (fun θ => f θ i + PPT.total L (f θ)) =
      E.eval (fun θ => f θ i) + PPT.total L (fun j => E.eval (fun θ => f θ j))
    rw [E.add, ih]

theorem scale_right (E : Average Θ K) (a : K) (f : Θ → K) :
    E.eval (fun θ => f θ * a) = E.eval f * a := by
  simpa only [CommRing.mul_comm] using E.scale a f

def mat (E : Average Θ K) {A B : Type} (X : Θ → A → B → K) : A → B → K :=
  fun i j => E.eval (fun θ => X θ i j)

theorem mul_left (E : Average Θ K) {A B C : Type} (F : Frame B)
    (X : A → B → K) (Y : Θ → B → C → K) :
    E.mat (fun θ => mul F X (Y θ)) = mul F X (E.mat Y) := by
  funext i j
  simp only [mat,mul,E.total_comm,E.scale]

theorem mul_right (E : Average Θ K) {A B C : Type} (F : Frame B)
    (X : Θ → A → B → K) (Y : B → C → K) :
    E.mat (fun θ => mul F (X θ) Y) = mul F (E.mat X) Y := by
  funext i j
  simp only [mat,mul,E.total_comm,E.scale_right]

end Average

variable [Hermitian K]

/-- First part of §4, prior to evaluating any individual coefficient. -/
theorem averaged_congruence (F : Frame A) (E : Average Θ K) (V W : Mat A K)
    (R D : Θ → Mat A K) (h : ∀ θ, R θ = mul F V (mul F (D θ) W)) :
    E.mat (fun θ => exchange (R θ)) =
      mul (F.prod F) (tensor (adj W) V)
        (mul (F.prod F) (E.mat (fun θ => exchange (D θ))) (adj (tensor (adj W) V))) := by
  simp only [h,pointwise_congruence,E.mul_left,E.mul_right]

/-- A diagonal matrix with entries given by a coordinate function. -/
def diagonal [DecidableEq A] (r : A → K) : Mat A K :=
  fun i j => if i = j then r i else 0

def coefficient (E : Average Θ K) (r : Θ → A → K) (i j : A) :=
  E.eval (fun θ => bar (r θ i) * r θ j)

/-- No off-exchange entry survives. This does not evaluate the angular
coefficient or assert a formula on the opposite-sign resonant locus. -/
theorem averaged_exchange_entry [DecidableEq A] (E : Average Θ K) (r : Θ → A → K)
    (i j k l : A) :
    E.mat (fun θ => exchange (diagonal (r θ))) (i,j) (k,l) =
      if i = l ∧ j = k then coefficient E r i j else 0 := by
  by_cases h₁ : i = l <;> by_cases h₂ : j = k
  · subst l; subst k
    simp [Average.mat, exchange, Trace.flip, tensor, adj, diagonal, coefficient]
  · subst l
    have e : (fun θ => exchange (diagonal (r θ)) (i,j) (k,i)) = (fun _ => 0) := by
      funext θ
      simp only [exchange, Trace.flip, tensor,adj,diagonal, Prod.swap,
        ite_eq_right h₂, Semiring.mul_zero]
    rw [Average.mat,e,E.zero]
    simp [h₂]
  · subst k
    have e : (fun θ => exchange (diagonal (r θ)) (i,j) (j,l)) = (fun _ => 0) := by
      funext θ
      simp only [exchange, Trace.flip,tensor,adj,diagonal,Prod.swap,ite_eq_right (Ne.symm h₁),
        Hermitian.bar_zero,Semiring.zero_mul]
    rw [Average.mat,e,E.zero]
    simp [h₁]
  · have e : (fun θ => exchange (diagonal (r θ)) (i,j) (k,l)) = (fun _ => 0) := by
      funext θ
      simp only [exchange,Trace.flip,tensor,adj,diagonal,Prod.swap,ite_eq_right h₂,Semiring.mul_zero]
    rw [Average.mat,e,E.zero]
    simp [h₁]

end PPT.Bridge.Exchange


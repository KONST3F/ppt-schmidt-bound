import PPT.Schur
import PPT.RationalPSD

/-!
A standalone constructive 2-by-2 calculation. No external
separability theorem is used. The result is for the Bell-diagonal
normal form, *not* a proof of the existence of that normal form.
-/

namespace PPT.Low
open Lean.Grind
open PPT.Rational
variable {K : Type} [Field K]

/-- Scalar facts that will be realized by ordinary complex numbers.
They say nothing about bipartite matrices or separability. -/
structure BellScalars (K : Type) [Field K] [Hermitian K] where
  imaginary : K
  sq_imaginary : imaginary*imaginary = -1
  bar_imaginary : bar imaginary = -imaginary
  cone_sqrt : ∀ a : K, Hermitian.cone a → ∃ t : K, t*bar t=a
  order_real : ∀ a : K, bar a=a → Hermitian.cone a ∨ Hermitian.cone (-a)

abbrev Pair2 := Bool × Bool

def bell (a d x y : K) (p q : Pair2) : K :=
  if p=q then (if p.1=p.2 then a else d)
  else if p.1≠q.1 ∧ p.2≠q.2 then (if p.1=p.2 then x else y) else 0

def sameDiag (z : K) (p q : Pair2) : K :=
  if p=q ∧ p.1=p.2 then z else 0

def diffDiag (z : K) (p q : Pair2) : K :=
  if p=q ∧ p.1≠p.2 then z else 0

theorem gamma_bell (a d x y : K) : gamma (bell a d x y) = bell a d y x := by
  funext p q
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

variable [Hermitian K]

theorem bar_half (z : K) : bar (z/2) = bar z/2 := by
  have B : bar (2:K)=2 := by
    have H : (2:K)=1+1 := by grind
    rw [H,Hermitian.bar_add,Hermitian.bar_one]
  rw [PPT.Rational.bar_div,B]

private theorem half_cone [IsCharP K 0] (S : BellScalars K) (z : K) (h : Hermitian.cone z) :
    Hermitian.cone (z/2) := by
  obtain ⟨v,hv⟩ := S.cone_sqrt z h
  have g := Hermitian.cone_norm (v/2)
  have he : (2:K)≠0 := by grind
  have F : (v/2)*bar (v/2)+(v/2)*bar (v/2) = z/2 := by
    rw [bar_half,← hv]
    grind
  exact F ▸ Hermitian.cone_add _ _ g g

private theorem bar_sign (s : Bool) : bar (if s then (-1:K) else 1) = if s then (-1:K) else 1 := by
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,Hermitian.bar_one,PPT.Rational.bar_neg]

def sign (s : Bool) : K := if s then -1 else 1

omit [Hermitian K] in
private theorem sign_square (s : Bool) : (sign (K:=K) s)^2=1 := by
  cases s <;> unfold sign <;> grind

private theorem ip_pair_eval {M : State Bool Bool K} (h : Positive M)
    (r s : Pair2) (e : K) (he : bar e=e) :
    Hermitian.cone (M r r + e*M r s + e*M s r + e^2*M s s) := by
  obtain ⟨I,F,X,hX⟩ := h
  let f (t : I) := (1:K)*X r t+e*X s t
  have h := ip_cone F.items f
  have E : ip F.items f f = M r r + e*M r s + e*M s r + e^2*M s s := by
    unfold f
    rw [ip_mix,ip_mix_right,ip_mix_right]
    simp only [Hermitian.bar_one,he,hX]
    grind
  exact E ▸ h

theorem bell_sign_cone [IsCharP K 0] (S : BellScalars K) {a d x y : K}
    (h : IsPPT (bell a d x y)) (s : Bool) :
    Hermitian.cone (a + sign s*x) ∧ Hermitian.cone (a + sign s*y) ∧
    Hermitian.cone (d + sign s*x) ∧ Hermitian.cone (d + sign s*y) := by
  have hn : bar (sign (K:=K) s)=sign s := bar_sign s
  have hQ := h.2
  rw [gamma_bell] at hQ
  have A := ip_pair_eval h.1 (false,false) (true,true) (sign s) hn
  have B := ip_pair_eval hQ (false,false) (true,true) (sign s) hn
  have C := ip_pair_eval hQ (false,true) (true,false) (sign s) hn
  have D := ip_pair_eval h.1 (false,true) (true,false) (sign s) hn
  simp only [bell,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,and_false,ite_true,ite_false,sign_square] at A B C D
  have fix (z w : K) (H : Hermitian.cone (z+sign s*w+sign s*w+1*z)) : Hermitian.cone (z+sign s*w) := by
    have F : (z+sign s*w+sign s*w+1*z)/2 = z+sign s*w := by
      have Q : (2:K)≠0 := by grind
      grind
    exact F ▸ half_cone S _ H
  exact ⟨fix a x A,fix a y B,fix d x C,fix d y D⟩

private def ket (u v : Bool → K) (p : Pair2) := u p.1 * v p.2
private def outer (u v : Bool → K) (p q : Pair2) : K := ket u v p * bar (ket u v q)

private theorem separable_outer (u v : Bool → K) : Separable (outer u v) := by
  refine ⟨Fin 1,Frame.fin 1,fun p _ => ket u v p, ?_, ?_⟩
  · intro p q
    change ket u v p * bar (ket u v q)+0=_
    exact Semiring.add_zero _
  · intro _
    exact ⟨u,v,fun _ _ => rfl⟩

private theorem weighted_outer (S : BellScalars K) (w : K) (hw : Hermitian.cone w)
    (u v : Bool → K) : Separable (fun p q => w*outer u v p q) := by
  obtain ⟨t,ht⟩ := S.cone_sqrt w hw
  have H := separable_outer (fun i => t*u i) v
  have E : outer (fun i => t*u i) v = (fun p q => w*outer u v p q) := by
    funext p q
    unfold outer ket
    rw [Hermitian.bar_mul,Hermitian.bar_mul,Hermitian.bar_mul,← ht]
    grind
  exact E ▸ H

private def delta (b : Bool) (x : Bool) : K := if x=b then 1 else 0
private def vector (z : K) (x : Bool) : K := if x then z else 1

private theorem diagonal_even_separable (S : BellScalars K) (w : K) (hw : Hermitian.cone w) :
    Separable (sameDiag w) := by
  have H := separable_sum
    (weighted_outer S w hw (delta false) (delta false))
    (weighted_outer S w hw (delta true) (delta true))
  have E : (fun p q => w*outer (delta false) (delta false) p q +
      w*outer (delta true) (delta true) p q) = sameDiag w := by
    funext p q
    rcases p with ⟨i,j⟩
    rcases q with ⟨k,l⟩
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [outer,ket,delta,sameDiag,Hermitian.bar_mul] <;> grind
  exact E ▸ H

private theorem diagonal_odd_separable (S : BellScalars K) (w : K) (hw : Hermitian.cone w) :
    Separable (diffDiag w) := by
  have H := separable_sum
    (weighted_outer S w hw (delta false) (delta true))
    (weighted_outer S w hw (delta true) (delta false))
  have E : (fun p q => w*outer (delta false) (delta true) p q +
      w*outer (delta true) (delta false) p q) = diffDiag w := by
    funext p q
    rcases p with ⟨i,j⟩
    rcases q with ⟨k,l⟩
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [outer,ket,delta,diffDiag,Hermitian.bar_mul] <;> grind
  exact E ▸ H

/-- Two equatorial product projectors, with odd/even parity averaging. -/
private theorem equatorial [IsCharP K 0] (S : BellScalars K) (w : K) (hw : Hermitian.cone w)
    (z e : K) (hn : z*bar z=1) (hz : z^2=(bar z)^2) (he : bar e=e) (he2 : e^2=1) :
    Separable (bell w w (w*e*(bar z)^2) (w*e)) := by
  have hc := half_cone S _ hw
  have H := separable_sum
    (weighted_outer S (w/2) hc (vector z) (vector (e*z)))
    (weighted_outer S (w/2) hc (vector (-z)) (vector (-(e*z))))
  have E : (fun p q => (w/2)*outer (vector z) (vector (e*z)) p q +
      (w/2)*outer (vector (-z)) (vector (-(e*z))) p q) =
      bell w w (w*e*(bar z)^2) (w*e) := by
    funext p q
    rcases p with ⟨i,j⟩
    rcases q with ⟨k,l⟩
    have h2 : (2:K)≠0 := by grind
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [outer,ket,vector,bell,Hermitian.bar_mul,PPT.Rational.bar_neg,
        Hermitian.bar_one,he] <;> grind
  exact E ▸ H

private theorem choose_sign (S : BellScalars K) (a : K) (ha : bar a=a) :
    ∃ s : Bool, Hermitian.cone (sign s*a) := by
  rcases S.order_real a ha with h|h
  · refine ⟨false,?_⟩
    change Hermitian.cone (1*a)
    rwa [Semiring.one_mul]
  · refine ⟨true,?_⟩
    change Hermitian.cone ((-1)*a)
    have E : (-1:K)*a = -a := by grind
    rwa [E]

/-- A PPT matrix in this Bell-diagonal form is separable, with explicit
product ensembles. The only hypotheses beyond PPT are the specified
form, real off-diagonals and the scalar structure. -/
theorem bell_ppt_separable [IsCharP K 0] (S : BellScalars K) {a d x y : K}
    (hx : bar x=x) (hy : bar y=y) (hp : IsPPT (bell a d x y)) :
    Separable (bell a d x y) := by
  let X := (x+y)/2
  let Y := (y-x)/2
  obtain ⟨s,hs⟩ := choose_sign S X (by unfold X; rw [bar_half,Hermitian.bar_add,hx,hy])
  obtain ⟨t,ht⟩ := choose_sign S Y (by unfold Y; rw [bar_half,bar_sub,hx,hy])
  let A := sign (K:=K) s*X
  let B := sign (K:=K) t*Y
  let w := A+B
  have hA : A*sign s=X := by have H := sign_square (K:=K) s; unfold A; grind
  have hB : B*sign t=Y := by have H := sign_square (K:=K) t; unfold B; grind
  have h2 : (2:K)≠0 := by grind
  have h0 := bell_sign_cone S hp false
  have h1 := bell_sign_cone S hp true
  have hw : w=x ∨ w=(-x) ∨ w=y ∨ w=(-y) := by
    cases s <;> cases t <;> unfold w A B X Y sign <;> grind
  have W : Hermitian.cone (a-w) ∧ Hermitian.cone (d-w) := by
    rcases hw with h | h | h | h <;> rw [h]
    · have hA := h1.1
      have hB := h1.2.2.1
      unfold sign at hA hB
      exact ⟨by grind,by grind⟩
    · have hA := h0.1
      have hB := h0.2.2.1
      unfold sign at hA hB
      exact ⟨by grind,by grind⟩
    · have hA := h1.2.1
      have hB := h1.2.2.2
      unfold sign at hA hB
      exact ⟨by grind,by grind⟩
    · have hA := h0.2.1
      have hB := h0.2.2.2
      unfold sign at hA hB
      exact ⟨by grind,by grind⟩
  have SepX := equatorial S A hs (1:K) (sign s)
    (by rw [Hermitian.bar_one]; exact Semiring.mul_one _) (by rw [Hermitian.bar_one]) (bar_sign s) (sign_square s)
  have SepY := equatorial S B ht S.imaginary (sign t)
    (by rw [S.bar_imaginary]; have H := S.sq_imaginary; grind) (by rw [S.bar_imaginary]; grind) (bar_sign t) (sign_square t)
  have H := separable_sum (separable_sum SepX SepY)
    (separable_sum (diagonal_even_separable S _ W.1) (diagonal_odd_separable S _ W.2))
  have E : (fun p q =>
      (bell A A (A*sign s*(bar (1:K))^2) (A*sign s) p q +
       bell B B (B*sign t*(bar S.imaginary)^2) (B*sign t) p q) +
      (sameDiag (a-w) p q + diffDiag (d-w) p q)) = bell a d x y := by
    have hi : (bar S.imaginary)^2=(-1:K) := by rw [S.bar_imaginary]; have H := S.sq_imaginary; grind
    funext p q
    rw [Hermitian.bar_one,hi,hA,hB]
    rcases p with ⟨i,j⟩
    rcases q with ⟨k,l⟩
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [bell,sameDiag,diffDiag] <;> (try dsimp only [w,X,Y]) <;> grind
  exact E ▸ H

end PPT.Low

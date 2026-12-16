import PPT.Linear

/-!
# Filtering the first subsystem and the strict pencil inequality

The data are the diagonalizing ensemble, diagonal coefficients and a
strict separating form. In particular no existence result for a separating
form is hidden here. The proof constructs a two-sided inverse for the
leading matrix and proves the eigenvalue inequality directly from the
quadratic identity, without assuming independent columns.
-/

namespace PPT.Singular
open Lean.Grind PPT.Trace

variable {K : Type} [Field K] {n : Nat} {I : Type}

def eye (n : Nat) (K : Type) [Field K] : Matrix n K := fun i j => if i = j then 1 else 0

theorem eye_left (A : Matrix n K) : mul (Frame.fin n) (eye n K) A = A := by
  funext i j
  change total (List.finRange n) (fun k => (if i=k then (1:K) else 0) * A k j) = A i j
  rw [← sigma_total,sigma_delta i (fun k => A k j)]

theorem eye_right (A : Matrix n K) : mul (Frame.fin n) A (eye n K) = A := by
  funext i j
  change total (List.finRange n) (fun k => A i k * (if k=j then 1 else 0)) = A i j
  rw [← sigma_total,← sigma_extract j (A i)]
  apply congrArg sigma
  funext k
  grind

theorem apply_mul (X Y : Matrix n K) (v : Fin n → K) (i : Fin n) :
    times (mul (Frame.fin n) X Y) v i = times X (times Y v) i := by
  unfold times
  simp only [sigma_total]
  exact congrFun (congrFun (mul_assoc_rect (Frame.fin n) (Frame.fin n) X Y
    (fun j (_ : Unit) => v j)) i) ()

theorem right_inverse (A B : Matrix n K) (inv : mul (Frame.fin n) A B = eye n K) :
    mul (Frame.fin n) B A = eye n K := by
  rcases square_dichotomy B with ⟨v,⟨j,hj⟩,hv⟩ | ho
  · have e := apply_mul A B v j
    rw [inv] at e
    change sigma (fun i => (if j=i then (1:K) else 0) * v i) =
      sigma (fun i => A j i * times B v i) at e
    simp only [sigma_delta,hv,Semiring.mul_zero,sigma_zero] at e
    exact False.elim (hj e)
  · have hh (j : Fin n) := ho (fun i => eye n K i j)
    let Z := fun i j => Classical.choose (hh j) i
    have e : mul (Frame.fin n) B Z = eye n K := by
      funext i j
      have e := Classical.choose_spec (hh j) i
      unfold times at e
      rw [sigma_total] at e
      exact e
    have q := mul_assoc (Frame.fin n) A B Z
    rw [inv,e,eye_left,eye_right] at q
    exact q ▸ e

def weighted (s : List I) (A : I → Matrix n K) (A₀ : Matrix n K)
    (z : I → K) (e : K) : Matrix n K := fun i j => combination s A z i j - e * A₀ i j

theorem weighted_null (s : List I) (A : I → Matrix n K) (A₀ : Matrix n K) (e : K) :
    weighted s A A₀ (fun _ => 0) e = fun i j => -(e * A₀ i j) := by
  funext i j
  simp only [weighted,combination,terms,Semiring.zero_mul,total_zero]
  grind

def scaled (B : Matrix n K) (A : I → Matrix n K) (c : I → K) :=
  fun i j k => c i * mul (Frame.fin n) B (A i) j k

theorem mul_scale (A B : Matrix n K) (r : K) :
    mul (Frame.fin n) A (fun i j => r * B i j) =
      fun i j => r * mul (Frame.fin n) A B i j := by
  funext i j
  unfold mul
  rw [← total_left]
  apply congrArg (total _)
  funext k
  grind

theorem scaled_test (s : List I) (A : I → Matrix n K) (A₀ B : Matrix n K)
    (c w : I → K) (e : K) (inv : mul (Frame.fin n) A₀ B = eye n K) :
    test s (scaled B A c) A₀ w e = weighted s A A₀ (fun i => w i * c i) e := by
  unfold test weighted combination scaled
  rw [mul_shifted,mul_terms_right]
  simp only [mul_scale,← mul_assoc,inv,eye_left,Semiring.mul_assoc]

variable [Hermitian K]

theorem sq_mul (u v : K) : sq (u * v) = sq u * sq v := by
  unfold sq
  rw [Hermitian.bar_mul]
  grind

theorem sq_zero : sq (0:K) = 0 := Semiring.zero_mul _

theorem sq_negative_one : sq (-(1:K)) = 1 := by
  have h : bar (-(1:K)) = -1 := by
    have a := bar_sub (0:K) 1
    rw [Hermitian.bar_one,Hermitian.bar_zero] at a
    have b : (0:K)-1 = -1 := by grind
    rw [b] at a
    exact a
  unfold sq
  rw [h]
  grind

theorem unit_in_cone : Hermitian.cone (1:K) := by
  have h := Hermitian.cone_norm (1:K)
  rw [Hermitian.bar_one,Semiring.one_mul] at h
  exact h

theorem unit_not_negative : ¬Hermitian.cone (-(1:K)) := by
  intro h
  have e := Hermitian.pointed (1:K) (-1) unit_in_cone h (by grind)
  exact Field.zero_ne_one e.symm

def StrictSign (W : Matrix (n+1) K → K) : Prop :=
  ∀ Z, RankLE n (fun p => Z p.1 p.2) → Z ≠ (fun _ _ => 0) →
    Hermitian.cone (W Z) ∧ W Z ≠ 0

def Diagonal (s : List I) (A : I → Matrix n K) (A₀ : Matrix n K)
    (b : I → K) (W : Matrix n K → K) : Prop :=
  ∀ z e, W (weighted s A A₀ z e) = total s (fun i => b i * sq (z i)) - sq e

theorem leading_inverse (s : List I) (A : I → Matrix (n+1) K) (A₀ : Matrix (n+1) K)
    (b : I → K) (W : Matrix (n+1) K → K)
    (sign : StrictSign W) (diag : Diagonal s A A₀ b W) :
    ∃ B, mul (Frame.fin (n+1)) A₀ B = eye (n+1) K ∧
         mul (Frame.fin (n+1)) B A₀ = eye (n+1) K := by
  have zero := diag (fun _ => 0) 0
  have neg := diag (fun _ => 0) (-1)
  have f : (fun i j => -((-1:K)*A₀ i j)) = A₀ := by funext i j; grind
  have m : (fun _ _ : Fin (n+1) => -(0:K)) = (fun _ _ => 0) := by funext i j; grind
  simp only [weighted_null,Semiring.zero_mul,m,sq_zero,Semiring.mul_zero,total_zero] at zero
  simp only [weighted_null,f,sq_zero,sq_negative_one,Semiring.mul_zero,total_zero] at neg
  have nz : A₀ ≠ (fun _ _ => 0) := by
    intro h
    rw [h,zero] at neg
    have hn : (0:K) ≠ 1 := Field.zero_ne_one
    grind
  have full : ¬RankLE n (fun p => A₀ p.1 p.2) := by
    intro hr
    have hp := (sign A₀ hr nz).1
    rw [neg] at hp
    have hx : (0:K)-1 = -1 := by grind
    rw [hx] at hp
    exact unit_not_negative hp
  obtain ⟨B,hB⟩ := right_division A₀ (eye (n+1) K) full
  exact ⟨B,hB,right_inverse _ _ hB⟩

theorem strict_inequality (F : Frame I) (A : I → Matrix (n+1) K)
    (A₀ B : Matrix (n+1) K) (b c : I → K) (W : Matrix (n+1) K → K)
    (sign : StrictSign W) (diag : Diagonal F.items A A₀ b W)
    (inv : mul (Frame.fin (n+1)) A₀ B = eye (n+1) K)
    (hc : ∀ i, b i * sq (c i) = 1)
    (w : I → K) (nz : ∃ i, w i ≠ 0) {e : K}
    (hev : HasEigenvalue (combination F.items (scaled B A c) w) e) :
    Hermitian.cone (total F.items (fun i => sq (w i)) - sq e) ∧
      total F.items (fun i => sq (w i)) - sq e ≠ 0 := by
  let z := fun i => w i * c i
  have norm : (fun i => b i * sq (z i)) = (fun i => sq (w i)) := by
    funext i
    unfold z
    rw [sq_mul]
    have := hc i
    grind
  have htest := diag z e
  rw [norm] at htest
  have hn : weighted F.items A A₀ z e ≠ (fun _ _ => 0) := by
    intro h
    have hn' : weighted F.items A A₀ z 0 = weighted F.items A A₀ (fun _ => 0) (-e) := by
      rw [weighted_null]
      funext i j
      have q := congrFun (congrFun h i) j
      change combination F.items A z i j - e*A₀ i j = 0 at q
      unfold weighted
      grind
    have hn₀ := diag z 0
    rw [hn',diag,norm,sq_zero] at hn₀
    simp only [Semiring.mul_zero,total_zero] at hn₀
    have hc₀ : Hermitian.cone (total F.items (fun i => sq (w i))) :=
      ip_cone F.items w
    have hn₂ : total F.items (fun i => sq (w i)) + sq (-e) = 0 := by grind
    have hn₃ := Hermitian.pointed _ _ hc₀ (Hermitian.cone_norm (-e)) hn₂
    obtain ⟨i,hi⟩ := nz
    exact hi (congrFun (ip_definite F w hn₃) i)
  have hr := filtered_rank _ hev A₀
  change RankLE n (fun p => test F.items (scaled B A c) A₀ w e p.1 p.2) at hr
  rw [scaled_test _ _ _ _ _ _ _ inv] at hr
  rw [← htest]
  exact sign _ hr hn

theorem filter_ensemble (F : Frame I) (A : I → Matrix n K) (B : Matrix n K)
    (h : IsPPT (density F.items A)) :
    IsPPT (density F.items (fun i => mul (Frame.fin n) B (A i))) := by
  let X := fun i : Fin n × Fin n => fun t => A t i.1 i.2
  have he : density F.items (fun i => mul (Frame.fin n) B (A i)) =
      act (Frame.fin n) B (density F.items A) := by
    funext u v
    exact act_gram (Frame.fin n) B F X (fun _ _ => rfl) u v
  rw [he]
  exact act_ppt _ _ h

def attach (A₀ : Matrix n K) (A : I → Matrix n K) : Option I → Matrix n K :=
  fun i => Option.elim i A₀ A

/-- Normalization with one leading identity matrix. This proves ordinary
PPT of the filtered ensemble and strict separation at every eigenvalue
for each nonzero coefficient vector. No uniformity or perturbation
assertion is included. -/
theorem normalized_pencil (F : Frame I) (A : I → Matrix (n+1) K)
    (A₀ : Matrix (n+1) K) (b c : I → K) (W : Matrix (n+1) K → K)
    (sign : StrictSign W) (diag : Diagonal F.items A A₀ b W)
    (hc : ∀ i, b i * sq (c i) = 1)
    (ppt : IsPPT (density F.opt.items (attach A₀ A))) :
    ∃ B, mul (Frame.fin (n+1)) A₀ B = eye (n+1) K ∧
         mul (Frame.fin (n+1)) B A₀ = eye (n+1) K ∧
      IsPPT (density F.opt.items (attach (eye (n+1) K)
        (fun i => mul (Frame.fin (n+1)) B (A i)))) ∧
      ∀ w : I → K, (∃ i, w i ≠ 0) →
      ∀ e, HasEigenvalue (combination F.items (scaled B A c) w) e →
        Hermitian.cone (total F.items (fun i => sq (w i)) - sq e) ∧
          total F.items (fun i => sq (w i)) - sq e ≠ 0 := by
  obtain ⟨B,hB,hB'⟩ := leading_inverse _ _ _ _ _ sign diag
  refine ⟨B,hB,hB',?_,fun w nz _ hev => strict_inequality F A A₀ B b c W sign diag hB hc w nz hev⟩
  have he : (fun i => mul (Frame.fin (n+1)) B (attach A₀ A i)) =
      attach (eye (n+1) K) (fun i => mul (Frame.fin (n+1)) B (A i)) := by
    funext i
    cases i with
    | none => exact hB'
    | some i => rfl
  rw [← he]
  exact filter_ensemble F.opt _ B ppt

end PPT.Singular

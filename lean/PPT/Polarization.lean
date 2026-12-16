import PPT.Deflation

/-!
# Row contraction from the pencil test

For the unnormalized symmetric trace matrix Hᵢⱼ = tr(Yᵢ Yⱼ), test the
two coefficient vectors n eᵢ ± conjugate(Hᵢ,·). The positive and negative
real-part bounds on tr of the squared pencil cancel the pure terms.
Over the abstract cone we retain a harmless positive natural factor.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] {I : Type} {n m : Nat}

theorem sigma_constant (n : Nat) (a : K) :
    sigma (fun _ : Fin n => a) = (n:K)*a := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Semiring.zero_mul]; rfl
  | succ n ih =>
    rw [sigma,Semiring.natCast_succ]
    grind

theorem trace_difference (G : Frame I) (U V : Mat I K) :
    tr G (mul G (add U V) (add U V)) - tr G (mul G (sub U V) (sub U V)) =
      4*tr G (mul G U V) := by
  rw [add_mul,mul_add,mul_add,sub_mul,mul_sub,mul_sub]
  simp only [tr_add,tr_sub]
  rw [tr_cycle G V U]
  grind

/-- A trace row before its 1/n normalization. -/
def traceRow (Y : Fin m → Matrix n K) (i j : Fin m) :=
  tr (Frame.fin n) (mul (Frame.fin n) (Y i) (Y j))

theorem traceRow_symm (Y : Fin m → Matrix n K) (i j : Fin m) :
    traceRow Y i j = traceRow Y j i := tr_cycle _ _ _

def spike (i : Fin m) (a : K) (j : Fin m) := (if i=j then 1 else 0)*a

theorem combination_spike (Y : Fin m → Matrix n K) (i : Fin m) (a : K) :
    combination (List.finRange m) Y (spike i a) = smul a (Y i) := by
  funext u v
  change total (List.finRange m) (fun j => (if i=j then 1 else 0)*a*Y j u v) =
    a * Y i u v
  simp only [Semiring.mul_assoc,← sigma_total,sigma_delta]

theorem combination_add (s : List I) (Y : I → Matrix n K) (u v : I → K) :
    combination s Y (fun i => u i + v i) = add (combination s Y u) (combination s Y v) := by
  funext i j
  simp only [combination,terms,Semiring.right_distrib,total_add,add]

theorem combination_sub (s : List I) (Y : I → Matrix n K) (u v : I → K) :
    combination s Y (fun i => u i - v i) = sub (combination s Y u) (combination s Y v) := by
  funext i j
  simp only [combination,terms,← total_sub,sub]
  apply congrArg (total _)
  funext k
  grind

variable [Hermitian K]

theorem sigma_cone (f : Fin m → K) (h : ∀ i, Hermitian.cone (f i)) :
    Hermitian.cone (sigma f) := by
  induction m with
  | zero => exact Hermitian.cone_zero
  | succ m ih => exact Hermitian.cone_add _ _ (h 0) (ih _ (fun i => h i.succ))

theorem bar_sigma (f : Fin m → K) :
    bar (sigma f) = sigma (fun i => bar (f i)) := by
  rw [sigma_total,total_bar,← sigma_total]

theorem disk_signs (b z : K) (h : Hermitian.cone (b - sq z)) :
    Hermitian.cone (2*b - (z*z + bar (z*z))) ∧
    Hermitian.cone (2*b + (z*z + bar (z*z))) := by
  have t := Hermitian.cone_add _ _ h h
  have p := Hermitian.cone_add _ _ t (Hermitian.cone_norm (z-bar z))
  have q := Hermitian.cone_add _ _ t (Hermitian.cone_norm (z+bar z))
  simp only [bar_sub,Hermitian.bar_add,Hermitian.bar_bar,sq] at p q
  rw [Hermitian.bar_mul]
  constructor
  · rw [show 2*b - (z*z + bar z*bar z) = b-z*bar z+(b-z*bar z)+
      (z-bar z)*(bar z-z) by grind]
    exact p
  · rw [show 2*b + (z*z + bar z*bar z) = b-z*bar z+(b-z*bar z)+
      (z+bar z)*(bar z+z) by grind]
    exact q

def traceSq (A : Matrix n K) := tr (Frame.fin n) (mul (Frame.fin n) A A)

theorem real_trace_bounds (alg : EigenvalueExists K)
    (A : Matrix n K) (b : K) (disk : ∀ z, HasEigenvalue A z → Hermitian.cone (b - sq z)) :
    Hermitian.cone (2*(n:K)*b - (traceSq A + bar (traceSq A))) ∧
    Hermitian.cone (2*(n:K)*b + (traceSq A + bar (traceSq A))) := by
  obtain ⟨z,hz,_,h2⟩ := spectral_moments alg A
  have h (i : Fin n) := disk_signs b (z i) (disk _ (hz i))
  have s := sigma_cone _ (fun i => (h i).1)
  have t := sigma_cone _ (fun i => (h i).2)
  rw [sigma_sub,sigma_constant,sigma_add] at s
  rw [sigma_add,sigma_constant,sigma_add] at t
  unfold traceSq
  rw [h2,bar_sigma,show 2*(n:K)*b = (n:K)*(2*b) by grind]
  exact ⟨s,t⟩

def normSq (s : List I) (x : I → K) := total s (fun i => sq (x i))

def conjugate (x : I → K) := fun i => bar (x i)

theorem normSq_conjugate (s : List I) (x : I → K) : normSq s (conjugate x) = normSq s x := by
  apply congrArg (total s)
  funext i
  simp only [conjugate,sq,Hermitian.bar_bar]
  grind

theorem normSq_spike (i : Fin m) (a : K) :
    normSq (List.finRange m) (spike i a) = sq a := by
  rw [normSq,← sigma_total]
  have h : (fun j => sq (spike i a j)) = fun j => (if i=j then 1 else 0)*sq a := by
    funext j
    by_cases h : i = j <;> simp only [spike,h,ite_true,ite_false,
      Semiring.zero_mul,Semiring.one_mul,sq_zero]
  rw [h,sigma_delta i (fun _ => sq a)]

theorem normSq_sum (s : List I) (x y : I → K) :
    normSq s (fun i => x i + y i) + normSq s (fun i => x i - y i) =
      2*(normSq s x + normSq s y) := by
  simp only [normSq,← total_add,← total_left]
  apply congrArg (total _)
  funext i
  simp only [sq,Hermitian.bar_add,bar_sub]
  grind

theorem trace_row_eval (Y : Fin m → Matrix n K) (i : Fin m) :
    tr (Frame.fin n) (mul (Frame.fin n) (Y i)
      (combination (List.finRange m) Y (conjugate (traceRow Y i)))) =
      normSq (List.finRange m) (traceRow Y i) := by
  unfold combination
  rw [mul_terms_right,tr_terms]
  apply congrArg (total _)
  funext j
  change tr (Frame.fin n) (mul (Frame.fin n) (Y i)
    (smul (bar (traceRow Y i j)) (Y j))) = sq (traceRow Y i j)
  rw [mul_smul,tr_smul]
  unfold sq traceRow
  grind

theorem polarization (Y : Fin m → Matrix n K) (i : Fin m) (d : K) :
    let s := List.finRange m
    let u := spike i d
    let v := conjugate (traceRow Y i)
    traceSq (combination s Y (fun j => u j + v j)) -
      traceSq (combination s Y (fun j => u j - v j)) =
      4*(d * normSq s (traceRow Y i)) := by
  dsimp only
  rw [combination_add,combination_sub,combination_spike]
  unfold traceSq
  rw [trace_difference,smul_mul,tr_smul,trace_row_eval]

def DiskTest (Y : Fin m → Matrix n K) : Prop :=
  ∀ (w : Fin m → K) (z : K), HasEigenvalue (combination (List.finRange m) Y w) z →
      Hermitian.cone (normSq (List.finRange m) w - sq z)

/-- The row of the unnormalized symmetric trace matrix has squared
norm at most n². The factor 4n is retained, since our abstract cone
need not be closed under division by a positive integer. -/
theorem row_contraction (alg : EigenvalueExists K) (Y : Fin m → Matrix n K)
    (disk : DiskTest Y) (i : Fin m) :
    Hermitian.cone (4 * (n:K) * ((n:K)*(n:K) -
      total (List.finRange m) (fun j => sq (traceRow Y i j)))) := by
  let s := List.finRange m
  let u := spike i (n:K)
  let v := conjugate (traceRow Y i)
  let x := fun j => u j + v j
  let y := fun j => u j - v j
  let t := traceSq (combination s Y x)
  let w := traceSq (combination s Y y)
  let r := normSq s (traceRow Y i)
  have dn : bar (n:K) = (n:K) := (Squares.natural n).real
  have rn : bar r = r := (Squares.sum s _ (fun j => .norm (traceRow Y i j))).real
  have ht : t-w = 4*((n:K)*r) := polarization Y i (n:K)
  have hb := congrArg bar ht
  have h4 : bar (4:K) = 4 := by
    have e : (4:K) = (1+1)+(1+1) := by grind
    rw [e]
    simp only [Hermitian.bar_add,Hermitian.bar_one]
  rw [bar_sub,Hermitian.bar_mul,Hermitian.bar_mul,h4,dn,rn] at hb
  have hu : normSq s u = (n:K)*(n:K) := by
    unfold u s
    rw [normSq_spike,sq,dn]
  have hv : normSq s v = r := normSq_conjugate _ _
  have hs : normSq s x + normSq s y = 2*((n:K)*(n:K) + r) := by
    rw [← hu,← hv]
    exact normSq_sum s u v
  have hp := (real_trace_bounds alg _ _ (disk x)).1
  have hm := (real_trace_bounds alg _ _ (disk y)).2
  have e : 4 * (n:K) * ((n:K)*(n:K) - r) =
      (2*(n:K)*normSq s x - (t + bar t)) + (2*(n:K)*normSq s y + (w + bar w)) := by
    have := congrArg (fun z => 2*(n:K)*z) hs
    grind
  change Hermitian.cone (4 * (n:K) * ((n:K)*(n:K) - r))
  rw [e]
  exact Hermitian.cone_add _ _ hp hm

theorem disk_of_strict (Y : Fin m → Matrix n K)
    (strict : ∀ w : Fin m → K, (∃ i, w i ≠ 0) →
      ∀ z, HasEigenvalue (combination (List.finRange m) Y w) z →
        Hermitian.cone (normSq (List.finRange m) w - sq z)) :
    DiskTest Y := by
  intro w z hz
  by_cases nz : ∃ i, w i ≠ 0
  · exact strict w nz z hz
  have hw : w = fun _ => 0 := by
    funext j
    exact Classical.byContradiction (fun h => nz ⟨j,h⟩)
  subst w
  obtain ⟨v,⟨j,hj⟩,hv⟩ := hz
  have h := hv j
  simp only [combination,terms,Semiring.zero_mul,total_zero,sigma_zero] at h
  have z0 : z = 0 := by grind
  rw [z0]
  simp only [normSq,sq_zero,total_zero]
  rw [show (0:K)-0 = 0 by grind]
  exact Hermitian.cone_zero

/-- Both quadratic estimates after filtering the leading column.
The only spectral property of the field used is eigenvalue existence. -/
theorem filtered_estimates (alg : EigenvalueExists K)
    (A : Fin m → Matrix (n+1) K) (A₀ : Matrix (n+1) K)
    (b c : Fin m → K) (W : Matrix (n+1) K → K)
    (sign : StrictSign W) (diagW : Diagonal (List.finRange m) A A₀ b W)
    (hc : ∀ i, b i * sq (c i) = 1)
    (ppt : IsPPT (density (Frame.fin m).opt.items (attach A₀ A))) :
    ∃ B, mul (Frame.fin (n+1)) A₀ B = eye (n+1) K ∧
         mul (Frame.fin (n+1)) B A₀ = eye (n+1) K ∧
      IsPPT (density (Frame.fin m).opt.items (attach (eye (n+1) K)
        (fun i => mul (Frame.fin (n+1)) B (A i)))) ∧
      DiskTest (scaled B A c) ∧
      ∀ i : Fin m, Hermitian.cone (4 * ((n+1:Nat):K) *
        (((n+1:Nat):K)*((n+1:Nat):K) -
          total (List.finRange m) (fun j => sq (traceRow (scaled B A c) i j)))) := by
  obtain ⟨B,h₁,h₂,hp,hs⟩ := normalized_pencil (Frame.fin m) A A₀ b c W sign diagW hc ppt
  have h : DiskTest (scaled B A c) := disk_of_strict _ (fun w nz z hz => (hs w nz z hz).1)
  exact ⟨B,h₁,h₂,hp,h,row_contraction alg _ h⟩

end PPT.Inertia


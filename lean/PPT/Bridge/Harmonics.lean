import PPT.Bridge.Exchange
import PPT.Linear

/-!
# Finite Cayley harmonic calculation

We assume a linear averaging functional and the integer Fourier
orthogonality of abstract characters. We prove the complete finite
geometric-truncation identity; no infinite sums or convergence axioms
occur in these statements. The limit passage is left separate.
-/

namespace PPT.Bridge.Harmonics

open Lean.Grind PPT PPT.Trace PPT.Singular PPT.Bridge.Exchange

variable {K Θ : Type} [Field K] [Hermitian K]

/-- Character laws needed in the angular calculation. No geometric or
topological structure on the parameter space is imposed. -/
structure Characters (E : Average Θ K) where
  wave : Int → Θ → K
  add : ∀ i j θ, wave i θ * wave j θ = wave (i+j) θ
  conjugate : ∀ i θ, bar (wave i θ) = wave (-i) θ
  mean : ∀ i, E.eval (wave i) = if i = 0 then 1 else 0

def frequency (e : Bool) (k : Nat) : Int :=
  if e then 2*(k : Int)+1 else -(2*(k : Int)+1)

theorem frequency_eq_iff (e f : Bool) (i j : Nat) :
    frequency e i = frequency f j ↔ e = f ∧ i = j := by
  cases e <;> cases f <;> simp [frequency] <;> omega

theorem mean_product {E : Average Θ K} (C : Characters E) (i j : Int) (a b : K) :
    E.eval (fun θ => bar (a * C.wave (-i) θ) * (b * C.wave (-j) θ)) =
      if i = j then bar a * b else 0 := by
  have h : (fun θ => bar (a * C.wave (-i) θ) * (b * C.wave (-j) θ)) =
      (fun θ => (bar a * b) * C.wave (i-j) θ) := by
    funext θ
    simp only [Hermitian.bar_mul,C.conjugate,Int.neg_neg,Int.sub_eq_add_neg,← C.add]
    grind
  rw [h,E.scale,C.mean]
  by_cases hh : i = j
  · subst j
    simp [Semiring.mul_one]
  · have hn : i-j ≠ 0 := by omega
    simp [hh,hn,Semiring.mul_zero]

def series {E : Average Θ K} (C : Characters E) (e : Bool) {N : Nat}
    (a : Fin N → K) (θ : Θ) : K :=
  PPT.total (List.finRange N) (fun k => a k * C.wave (-frequency e k.val) θ)

/-- Matching modes survive only when the signs agree. -/
theorem mean_series {E : Average Θ K} (C : Characters E) (e f : Bool) {N : Nat}
    (a b : Fin N → K) :
    E.eval (fun θ => bar (series C e a θ) * series C f b θ) =
      if e = f then PPT.total (List.finRange N) (fun k => bar (a k)*b k) else 0 := by
  simp only [series,total_bar,totals_product,E.total_comm,mean_product,frequency_eq_iff]
  by_cases h : e = f
  · subst f
    simp only [true_and,↓reduceIte]
    apply congrArg (PPT.total _)
    funext i
    rw [← sigma_total, ← sigma_delta i (fun j => bar (a i)*b j)]
    apply congrArg sigma
    funext j
    by_cases hj : i = j
    · simp [hj,Semiring.one_mul]
    · have hval : i.val ≠ j.val := fun h => hj (Fin.eq_of_val_eq h)
      simp [hj,hval,Semiring.zero_mul]
  · simp [h,PPT.total_zero]

def truncate {E : Average Θ K} (C : Characters E) (e : Bool) (q : K) (N : Nat) (θ : Θ) :=
  (1+q) * series C e (fun k : Fin N => (-q)^k.val) θ

theorem bar_pow (a : K) (n : Nat) : bar (a^n) = (bar a)^n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => simp only [Semiring.pow_succ,Hermitian.bar_mul,ih]

theorem bar_neg (a : K) : bar (-a) = -bar a := by
  have hh : -a = 0-a := by grind
  rw [hh,bar_sub,Hermitian.bar_zero]
  grind

omit [Hermitian K] in
theorem product_power (a b : K) (n : Nat) : a^n*b^n = (a*b)^n := by
  induction n with
  | zero => simp [Semiring.pow_zero,Semiring.one_mul]
  | succ n ih => simp only [Semiring.pow_succ,← ih]; grind

theorem aligned_powers (p q : K) (n : Nat) : bar ((-p)^n)*(-q)^n = (bar p*q)^n := by
  rw [bar_pow,bar_neg,product_power]
  have h : (-bar p)*(-q) = bar p*q := by grind
  rw [h]

/-- The angular mean of the product of truncated Cayley series, before
any limit is taken. In particular the opposite-sign value is already
exactly zero at every finite truncation, including at a repeated pole. -/
theorem mean_truncate {E : Average Θ K} (C : Characters E) (e f : Bool) (p q : K) (N : Nat) :
    E.eval (fun θ => bar (truncate C e p N θ) * truncate C f q N θ) =
      if e = f then (1+bar p)*(1+q) * PPT.total (List.finRange N) (fun k => (bar p*q)^k.val)
      else 0 := by
  have h : (fun θ => bar (truncate C e p N θ) * truncate C f q N θ) =
      (fun θ => ((1+bar p)*(1+q)) *
        (bar (series C e (fun k : Fin N => (-p)^k.val) θ) *
          series C f (fun k : Fin N => (-q)^k.val) θ)) := by
    funext θ
    simp only [truncate,Hermitian.bar_mul,Hermitian.bar_add,Hermitian.bar_one]
    grind
  rw [h,E.scale,mean_series]
  by_cases hh : e = f <;> simp [hh,aligned_powers,Semiring.mul_zero]

omit [Hermitian K] in
/-- Finite geometric sum, denominator-cleared. -/
theorem geometric (q : K) (N : Nat) :
    (1-q) * PPT.total (List.finRange N) (fun k => q^k.val) = 1-q^N := by
  induction N with
  | zero => simp [List.finRange_zero,PPT.total,Semiring.pow_zero]; grind
  | succ N ih =>
    rw [List.finRange_succ]
    have h : PPT.total (0 :: List.map Fin.succ (List.finRange N))
        (fun k => q^k.val) = 1+q*PPT.total (List.finRange N) (fun k => q^k.val) := by
      change q^0 + PPT.total ((List.finRange N).map Fin.succ) (fun k => q^k.val) = _
      rw [total_map,← PPT.total_left]
      simp only [Fin.val_succ,Semiring.pow_zero]
      apply congrArg (fun t => 1+t)
      apply congrArg (PPT.total _)
      funext k
      simp only [Semiring.pow_succ]
      grind
    rw [h,Semiring.pow_succ]
    have := congrArg (fun z => q*z) ih
    grind

theorem same_sign_residual {E : Average Θ K} (C : Characters E) (e : Bool)
    (p q : K) (N : Nat) :
    (1-bar p*q)*E.eval (fun θ => bar (truncate C e p N θ) * truncate C e q N θ) =
      ((1+bar p)*(1+q))*(1-(bar p*q)^N) := by
  simp only [mean_truncate,↓reduceIte]
  have qg := geometric (bar p*q) N
  have := congrArg (fun z => ((1+bar p)*(1+q))*z) qg
  grind

section Cayley

def cayley (z : K) : K := (1-z)/(1+z)

omit [Hermitian K] in
theorem cayley_den (p : K) (h : 1+p ≠ 0) : (1+p)*cayley p = 1-p := by
  rw [cayley,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel h
  grind

omit [Hermitian K] in
theorem cayley_num (p : K) (h : 1+p ≠ 0) : (1+p)*(1+cayley p) = 2 := by
  have := cayley_den p h
  grind

omit [Hermitian K] in
theorem cayley_den_product (p q : K) (hp : 1+p ≠ 0) (hq : 1+q ≠ 0) :
    (1-cayley p*cayley q)*(1+p)*(1+q) = 2*(p+q) := by
  calc
    _ = (1+p)*(1+q) - ((1+p)*cayley p)*((1+q)*cayley q) := by grind
    _ = (1+p)*(1+q) - (1-p)*(1-q) := by rw [cayley_den _ hp,cayley_den _ hq]
    _ = _ := by grind

omit [Hermitian K] in
theorem cayley_num_product (p q : K) (hp : 1+p ≠ 0) (hq : 1+q ≠ 0) :
    ((1+cayley p)*(1+cayley q))*(1+p)*(1+q) = 4 := by
  calc
    _ = ((1+p)*(1+cayley p))*((1+q)*(1+cayley q)) := by grind
    _ = _ := by rw [cayley_num _ hp,cayley_num _ hq]; grind

omit [Hermitian K] in
/-- The rational simplification after the geometric residual vanishes. -/
theorem cayley_limit_algebra (p q c : K) (hp : 1+p ≠ 0) (hq : 1+q ≠ 0) (h2 : (2:K) ≠ 0)
    (h : (1-cayley p*cayley q)*c = (1+cayley p)*(1+cayley q)) :
    (p+q)*c = 2 := by
  have h' := congrArg (fun z => z*(1+p)*(1+q)) h
  have hc : ((1-cayley p*cayley q)*c)*(1+p)*(1+q) =
      ((1-cayley p*cayley q)*(1+p)*(1+q))*c := by grind
  rw [hc,cayley_den_product _ _ hp hq,cayley_num_product _ _ hp hq] at h'
  have := Field.mul_inv_cancel h2
  have := congrArg (fun z => z*(2:K)⁻¹) h'
  grind

theorem bar_cayley (p : K) (hp : 1+p ≠ 0) : bar (cayley p) = cayley (bar p) := by
  have hb : 1+bar p ≠ 0 := by
    simpa only [Hermitian.bar_add,Hermitian.bar_one] using bar_ne hp
  have h := congrArg bar (cayley_den p hp)
  simp only [Hermitian.bar_add,Hermitian.bar_one,Hermitian.bar_mul,bar_sub] at h
  have hd := cayley_den (bar p) hb
  have := Field.mul_inv_cancel hb
  have := congrArg (fun z => z*(1+bar p)⁻¹) h
  have := congrArg (fun z => z*(1+bar p)⁻¹) hd
  grind

def signK (e : Bool) : K := if e then 1 else -1

/-- Conversion from the Cayley-scaled eigenvalues to the two signs.
The actual limiting equation, not the desired formula, is the input. -/
theorem equal_sign_cayley_coefficient (e : Bool) (x y c : K)
    (hx : 1+signK e*x ≠ 0) (hy : 1+signK e*y ≠ 0) (h2 : (2:K) ≠ 0)
    (he : let p := cayley (signK e*x); let q := cayley (signK e*y)
      (1-bar p*q)*c = (1+bar p)*(1+q)) :
    (bar x+y)*c = 2*signK e := by
  have hs : bar (signK e : K) = signK e := by
    cases e <;> simp [signK,bar_neg]
  have hb : 1+signK e*bar x ≠ 0 := by
    simpa only [Hermitian.bar_add,Hermitian.bar_one,Hermitian.bar_mul,hs] using bar_ne hx
  have hn := bar_cayley _ hx
  rw [Hermitian.bar_mul,hs] at hn
  change (1-bar (cayley (signK e*x))*cayley (signK e*y))*c =
    (1+bar (cayley (signK e*x)))*(1+cayley (signK e*y)) at he
  rw [hn] at he
  have e' := cayley_limit_algebra _ _ c hb hy h2 he
  cases e <;> simp only [signK,↓reduceIte] at e' ⊢ <;> grind

end Cayley

section Limits

/-- This is an interface for a genuine limit relation (not a total
limit function). The existence of each convergence used below is an
explicit input. -/
structure Limits (K : Type) [Field K] where
  tends : (Nat → K) → K → Prop
  unique : ∀ s a b, tends s a → tends s b → a = b
  const_tends : ∀ a, tends (fun _ => a) a
  add : ∀ s t a b, tends s a → tends t b → tends (fun n => s n + t n) (a+b)
  scale : ∀ c s a, tends s a → tends (fun n => c*s n) (c*a)

/-- The repeated-pole value follows from the convergence of the
angular averages alone: every term of this sequence is exactly zero. -/
theorem opposite_sign_limit {E : Average Θ K} (C : Characters E) (L : Limits K)
    (e f : Bool) (p q c : K) (h : e ≠ f)
    (hc : L.tends (fun N => E.eval (fun θ =>
      bar (truncate C e p N θ) * truncate C f q N θ)) c) : c = 0 := by
  have hh (N : Nat) := mean_truncate C e f p q N
  simp only [ite_eq_right h] at hh
  have he := funext hh
  rw [he] at hc
  exact L.unique _ _ _ hc (L.const_tends 0)

/-- Only the vanishing geometric power and convergence of the actual
averages are needed to pass the finite residual identity to the limit. -/
theorem same_sign_limit {E : Average Θ K} (C : Characters E) (L : Limits K)
    (e : Bool) (p q c : K)
    (hc : L.tends (fun N => E.eval (fun θ =>
      bar (truncate C e p N θ) * truncate C e q N θ)) c)
    (hg : L.tends (fun N => (bar p*q)^N) 0) :
    (1-bar p*q)*c = (1+bar p)*(1+q) := by
  let w := bar p*q
  let A := (1+bar p)*(1+q)
  have hg' := L.add _ _ _ _ (L.const_tends 1) (L.scale (-1) _ _ hg)
  have hg'' : L.tends (fun N : Nat => 1-w^N) 1 := by
    have e₁ : (fun N : Nat => (1:K)+(-1)*(bar p*q)^N) = (fun N => 1-w^N) := by
      funext N
      dsimp only [w]
      grind
    have e₂ : (1:K)+(-1)*0 = 1 := by grind
    rwa [e₁,e₂] at hg'
  have left := L.scale (1-w) _ _ hc
  have right := L.scale A _ _ hg''
  have he := funext (same_sign_residual C e p q)
  change L.tends (fun N =>
    (1-bar p*q)*E.eval (fun θ => bar (truncate C e p N θ) * truncate C e q N θ))
    ((1-bar p*q)*c) at left
  rw [he] at left
  simpa only [A,Semiring.mul_one] using L.unique _ _ _ left right

/-- The uniform-limit interface for the equal-sign coefficient formula.
The missing analytic fact is the convergence of the finite averages,
and the geometric-power limit, not the exchange coefficient identity. -/
theorem same_sign_cayley_limit {E : Average Θ K} (C : Characters E) (L : Limits K)
    (e : Bool) (x y c : K)
    (hx : 1+signK e*x ≠ 0) (hy : 1+signK e*y ≠ 0) (h2 : (2:K) ≠ 0)
    (hc : L.tends (fun N => E.eval (fun θ =>
      bar (truncate C e (cayley (signK e*x)) N θ) *
      truncate C e (cayley (signK e*y)) N θ)) c)
    (hg : L.tends (fun N =>
      (bar (cayley (signK e*x))*cayley (signK e*y))^N) 0) :
    (bar x+y)*c = 2*signK e := by
  exact equal_sign_cayley_coefficient e x y c hx hy h2
    (same_sign_limit C L _ _ _ _ hc hg)

/-- Given the two analytic convergence statements, the cleared angular
coefficient equations and the zero opposite-sign branch are conclusions.
No separately postulated resonant cancellation is needed. -/
theorem resolved_exchange_coefficients {E : Average Θ K} (C : Characters E) (L : Limits K)
    {I : Type} (e : I → Bool) (z : I → K) (c : I → I → K)
    (hden : ∀ i, 1+signK (e i)*z i ≠ 0) (h2 : (2:K) ≠ 0)
    (hc : ∀ i j, L.tends (fun N => E.eval (fun θ =>
      bar (truncate C (e i) (cayley (signK (e i)*z i)) N θ) *
      truncate C (e j) (cayley (signK (e j)*z j)) N θ)) (c i j))
    (hg : ∀ i j, e i = e j →
      L.tends (fun N => (bar (cayley (signK (e i)*z i))*cayley (signK (e j)*z j))^N) 0) :
    (∀ i j, (bar (z i)+z j)*c i j = signK (e i)+signK (e j)) ∧
    (∀ i j, e i ≠ e j → c i j = 0) := by
  have hn (i j : I) (h : e i ≠ e j) : c i j = 0 :=
    opposite_sign_limit C L _ _ _ _ _ h (hc i j)
  refine ⟨?_,hn⟩
  intro i j
  by_cases h : e i = e j
  · have hden' := hden j
    have hc' := hc i j
    have hg' := hg i j h
    rw [← h] at hden' hc' hg' ⊢
    have := same_sign_cayley_limit C L (e i) (z i) (z j) (c i j) (hden i) hden' h2 hc' hg'
    grind
  · rw [hn i j h]
    cases hi : e i <;> cases hj : e j <;> simp [hi,hj] at h ⊢ <;> simp [signK] <;> grind

end Limits

section Disk

open Std
open Lean.Grind.OrderedRing

/-- Polynomial proof of `|q|<1` for the real and imaginary parts
of the Cayley transform, from its cleared defining equations. -/
theorem cayley_unit_disk {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {x y a b : R} (hx : 0 < x)
    (hre : (1+x)*a-y*b = 1-x) (him : (1+x)*b+y*a = -y) :
    a^2+b^2 < 1 := by
  have hr := congrArg (fun z : R => z^2) hre
  have hi := congrArg (fun z : R => z^2) him
  have hD : ((1+x)^2+y^2)*(a^2+b^2) = (1-x)^2+y^2 := by grind
  have hx1 : 0 < 1+x := by grind
  have := mul_pos hx1 hx1
  have := sq_nonneg (a := y)
  have hd : 0 ≤ (1+x)^2+y^2 := by grind
  by_cases hh : a^2+b^2 < 1
  · exact hh
  have := mul_nonneg hd (show 0 ≤ a^2+b^2-1 by grind)
  grind

end Disk

end PPT.Bridge.Harmonics


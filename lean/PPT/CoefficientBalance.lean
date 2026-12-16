import PPT.MatchedSplit
import PPT.Bridge.Harmonics

/-!
# Balance of the two leading trace terms

The cleared coefficient equations alone yield the order between the
leading mean squares and a signed lower bound on their sum. In the
latter identity the nonnegative remainder is one more trace square, so
no Fourier series for tr Z is needed here.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
open PPT.Bridge.Harmonics
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] 
variable {I Θ : Type} {n m v : Nat}

theorem Coordinates.real_bar (L : Coordinates K R) (z : K) :
    L.re (bar z) = L.re z := by
  have hn := L.norm (1:K)
  rw [sq,Hermitian.bar_one,Semiring.one_mul,L.one] at hn
  have hi : L.im 1 = 0 := by
    by_cases hr : 0 < L.im 1
    · have := mul_pos hr hr
      grind
    by_cases hl : L.im 1 < 0
    · have := mul_pos (show 0 < -L.im 1 by grind) (show 0 < -L.im 1 by grind)
      grind
    grind
  have hs : sq (1+z) = 1+z+bar z+sq z := by
    rw [sq,sq,Hermitian.bar_add,Hermitian.bar_one]
    grind
  have hh := L.norm (1+z)
  rw [hs,L.add,L.add,L.add,L.one,L.im_add,hi,L.norm] at hh
  grind

theorem sign_bar (e : Bool) : bar (signK e : K) = signK e := by
  cases e <;> simp [signK,bar_neg]

theorem pair_sum (e f : Bool) (x y c : K)
    (hc : (bar x+y)*c = signK e + signK f)
    (hz : e ≠ f → c = 0) :
    c + bar x*y*c =
      (1+signK e*signK f) + bar (1-signK e*x)*(1-signK f*y)*c := by
  rw [bar_sub,Hermitian.bar_one,Hermitian.bar_mul,sign_bar]
  by_cases h : e = f
  · subst f
    cases e <;> simp [signK] at hc ⊢ <;> grind
  · rw [hz h]
    cases e <;> cases f <;> simp [signK] at h ⊢ <;> grind

/-- The order identity uses no division, including at a possible
opposite-side resonance. Both factors in each summand become
nonnegative after taking the real part. -/
theorem pair_diff (e f : Bool) (x y c : K)
    (hc : (bar x+y)*c = signK e + signK f)
    (hz : e ≠ f → c = 0) :
    2*(c - bar x*y*c) = sq c * ((signK e*x - sq y*bar (signK e*x)) +
      (bar (signK f*y) - sq x*(signK f*y))) := by
  by_cases h : e = f
  · subst f
    have hbar := congrArg bar hc
    simp only [Hermitian.bar_mul,Hermitian.bar_add,Hermitian.bar_bar,sign_bar] at hbar ⊢
    have he : sq c * ((signK e*x - sq y*(signK e*bar x)) + (signK e*bar y - sq x*(signK e*y))) =
        c*(1-bar x*y)*signK e*((x+bar y)*bar c) := by
      have h₁ : (signK e*x - sq y*(signK e*bar x)) + (signK e*bar y - sq x*(signK e*y)) =
          (1-bar x*y)*signK e*(x+bar y) := by unfold sq; grind
      have h₂ (u v w : K) : sq c * (u*v*w) = c*u*v*(w*bar c) := by unfold sq; grind
      rw [h₁,h₂]
    rw [he,hbar]
    cases e <;> simp only [signK,↓reduceIte] <;> grind
  · rw [hz h,sq_zero]
    grind

theorem side_nonneg (L : Coordinates K R) (e : Bool) (x : K)
    (h : if e then 0 < L.re x else L.re x < 0) : 0 ≤ L.re (signK e*x) := by
  cases e
  · have hh : signK false*x = 0-x := by simp [signK]; grind
    rw [hh,L.toReadout.sub,L.zero]
    simp at h
    grind
  · simpa only [signK,ite_true,Semiring.one_mul] using le_of_lt (show 0 < L.re x by simpa using h)

theorem real_pair_order (L : Coordinates K R) (e f : Bool) (x y c : K)
    (hx : if e then 0 < L.re x else L.re x < 0)
    (hy : if f then 0 < L.re y else L.re y < 0)
    (hux : Hermitian.cone (1-sq x)) (huy : Hermitian.cone (1-sq y))
    (hc : (bar x+y)*c = signK e + signK f)
    (hz : e ≠ f → c = 0) :
    L.re (bar x*y*c) ≤ L.re c := by
  have hh := congrArg L.re (pair_diff e f x y c hc hz)
  have h2 : bar (2:K) = 2 := by rw [show (2:K)=1+1 by grind,Hermitian.bar_add,Hermitian.bar_one]
  rw [L.real_mul _ _ h2,L.toReadout.two,L.toReadout.sub,L.real_mul _ _ (Squares.norm c).real,
    L.add,L.toReadout.sub,L.toReadout.sub,L.real_mul _ _ (Squares.norm y).real,
    L.real_mul _ _ (Squares.norm x).real,L.real_bar,L.real_bar] at hh
  have h1 := mul_nonneg (L.pos _ huy) (side_nonneg L e x hx)
  have h3 := mul_nonneg (L.pos _ hux) (side_nonneg L f y hy)
  have := mul_nonneg (show 0 ≤ L.re (sq c) from L.pos _ (Hermitian.cone_norm c))
    (show 0 ≤ L.re (1 - sq y) * L.re (signK e * x) + L.re (1 - sq x) * L.re (signK f * y) by grind)
  rw [L.toReadout.sub,L.toReadout.sub,L.one] at this
  grind

def response (E : Average Θ K) (r : Θ → Fin n → K) (x : Fin n → K) :=
  E.eval (fun t => sq (total (List.finRange n) (fun i => x i * r t i)))

theorem response_expand (E : Average Θ K) (r : Θ → Fin n → K) (x : Fin n → K) :
    response E r x = total (List.finRange n) (fun i => total (List.finRange n)
      (fun j => bar (x i)*x j*PPT.Bridge.Exchange.coefficient E r i j)) := by
  let s := List.finRange n
  have hh (t : Θ) : sq (total s (fun i => x i * r t i)) = total s (fun i =>
      total s (fun j => (bar (x i)*x j)*(bar (r t i)*r t j))) := by
    rw [sq,CommRing.mul_comm,total_bar,totals_product]
    apply congrArg (total s)
    funext i
    apply congrArg (total s)
    funext j
    rw [Hermitian.bar_mul]
    grind
  unfold response
  change E.eval (fun t => sq (total s (fun i => x i * r t i))) = _
  simp only [hh,E.total_comm,E.scale,s,PPT.Bridge.Exchange.coefficient]

theorem response_unit (E : Average Θ K) (r : Θ → Fin n → K) :
    response E r (fun _ => 1) = total (List.finRange n) (fun i => total (List.finRange n)
      (fun j => PPT.Bridge.Exchange.coefficient E r i j)) := by
  simp only [response_expand,Hermitian.bar_one,Semiring.one_mul]

theorem response_order (L : Coordinates K R) (E : Average Θ K) (r : Θ → Fin n → K)
    (e : Fin n → Bool) (z : Fin n → K)
    (hside : ∀ i, if e i then 0 < L.re (z i) else L.re (z i) < 0)
    (hu : ∀ i, Hermitian.cone (1-sq (z i)))
    (hc : ∀ i j, (bar (z i)+z j)*PPT.Bridge.Exchange.coefficient E r i j =
      signK (e i) + signK (e j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0) :
    L.re (response E r z) ≤ L.re (response E r (fun _ => 1)) := by
  rw [response_unit,response_expand]
  simp only [L.toReadout.total_real]
  exact PPT.Analytic.total_mono _ (fun i _ => PPT.Analytic.total_mono _ (fun j _ =>
    real_pair_order L _ _ _ _ _ (hside i) (hside j) (hu i) (hu j) (hc i j) (hz i j)))

theorem response_balance (E : Average Θ K) (r : Θ → Fin n → K)
    (e : Fin n → Bool) (z : Fin n → K)
    (hc : ∀ i j, (bar (z i)+z j)*PPT.Bridge.Exchange.coefficient E r i j =
      signK (e i) + signK (e j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0) :
    response E r (fun _ => 1) + response E r z =
      (n:K)*(n:K) +
      (total (List.finRange n) (fun i => (signK (e i):K))) *
        (total (List.finRange n) (fun i => (signK (e i):K))) +
      response E r (fun i => 1-signK (e i)*z i) := by
  have h (i j : Fin n) := pair_sum (e i) (e j) (z i) (z j) _ (hc i j) (hz i j)
  have he : (n:K) = total (List.finRange n) (fun _ => (1:K)) := by
    rw [← sigma_total,sigma_constant,Semiring.mul_one]
  rw [response_unit,response_expand,response_expand]
  rw [he,totals_product,totals_product]
  simp only [Semiring.one_mul,← total_add,h]

omit [Hermitian K] in
theorem response_matrix (V W : Matrix n K) (h : mul (Frame.fin n) W V = eye n K)
    (x y : Fin n → K) :
    let M := fun (z : Fin n → K) => mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W)
    tr (Frame.fin n) (mul (Frame.fin n) (M x) (M y)) =
      total (List.finRange n) (fun i => x i * y i) := by
  dsimp only
  have he : mul (Frame.fin n) (diagonal x) (diagonal y) = diagonal (fun i => x i*y i) := by
    funext i j
    rw [diagonal_right]
    unfold diagonal
    grind
  rw [← mul_assoc_rect _ _ (mul _ V _) V _,diagonal_product _ _ _ h,mul_assoc_rect,
    ← mul_assoc_rect _ _ (diagonal _) (diagonal _) W,he,conjugate_trace _ _ _ h,sigma_total]

theorem response_pos (E : Average Θ K) (V W : Matrix n K)
    (A : Θ → Matrix n K) (r : Θ → Fin n → K) (hE : MomentPos E A)
    (h : mul (Frame.fin n) W V = eye n K)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (x : Fin n → K) : Squares (response E r x) := by
  have hp := hE.first (mul (Frame.fin n) V (mul (Frame.fin n) (diagonal x) W))
  simp only [hA,response_matrix V W h] at hp
  exact hp

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem real_sign (L : Readout K R) (e : Bool) : L.re (signK e) = sign e := by
  cases e
  · have hh : (signK false:K) = 0-1 := by simp [signK]; grind
    rw [hh,L.sub,L.zero,L.one]
    simp [sign]
    grind
  · exact L.one

theorem real_response_balance (L : Coordinates K R) (E : Average Θ K)
    (V W : Matrix n K) (A : Θ → Matrix n K) (r : Θ → Fin n → K) (hE : MomentPos E A)
    (h : mul (Frame.fin n) W V = eye n K)
    (hA : ∀ t, A t = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal (r t)) W))
    (e : Fin n → Bool) (z : Fin n → K)
    (hc : ∀ i j, (bar (z i)+z j)*PPT.Bridge.Exchange.coefficient E r i j =
      signK (e i) + signK (e j))
    (hz : ∀ i j, e i ≠ e j → PPT.Bridge.Exchange.coefficient E r i j = 0) :
    (n:R)^2 + ((plusCount e:R)-(minusCount e:R))^2 ≤
      L.re (response E r (fun _ => 1)) + L.re (response E r z) := by
  have ht := congrArg L.re (response_balance E r e z hc hz)
  have he : bar (total (List.finRange n) (fun i => (signK (e i):K))) =
      total (List.finRange n) (fun i => (signK (e i):K)) := by simp only [total_bar,sign_bar]
  rw [L.add,L.add,L.add,L.real_mul _ _ (Squares.natural _).real,L.toReadout.natural,
    L.real_mul _ _ he,L.toReadout.total_real] at ht
  simp only [real_sign,total_imbalance] at ht
  have hp := L.pos _ (response_pos E V W A r hE h hA
    (fun i => 1-signK (e i)*z i)).cone
  unfold plusCount minusCount
  grind

/-- The diagonal coefficient equations imply conjugate symmetry.
Only the supplied opposite-side zero test is used at resonances. -/
theorem balanced_symmetry (L : Coordinates K R) (e : Fin n → Bool) (z : Fin n → K)
    (c : Fin n → Fin n → K)
    (hside : ∀ i, if e i then 0 < L.re (z i) else L.re (z i) < 0)
    (hc : ∀ i j, (bar (z i)+z j)*c i j = signK (e i) + signK (e j))
    (hz : ∀ i j, e i ≠ e j → c i j = 0) :
    ∀ i j, c j i = bar (c i j) := by
  intro i j
  by_cases h : e i = e j
  · have hden : bar (z j)+z i ≠ 0 := by
      intro he
      have hh := congrArg L.re he
      rw [L.add,L.real_bar,L.zero] at hh
      have hi := hside i
      have hj := hside j
      rw [h] at hi
      grind
    have hh := congrArg bar (hc i j)
    simp only [Hermitian.bar_add,Hermitian.bar_mul,Hermitian.bar_bar,sign_bar] at hh
    have hji := hc j i
    have he : (bar (z j)+z i)*c j i = (bar (z j)+z i)*bar (c i j) := by grind
    have := congrArg (fun t => (bar (z j)+z i)⁻¹*t) he
    have := Field.mul_inv_cancel hden
    grind
  · rw [hz i j h,hz j i (Ne.symm h),Hermitian.bar_zero]

end
end PPT.Inertia


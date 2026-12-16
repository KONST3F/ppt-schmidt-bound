import PPT.CanonicalRotation
import PPT.CayleyInput

/-!
# Positivity on a test algebra and the shifted-moment principle

The mean is assumed unital and positive on squares of regular functions
only. A complex linear extension to all functions need not be positive
outside that algebra. For a unit wave w and |p| < 1, the zero shifted
moments of (1+p w)f imply those of f. This uses just the variance bound
and the Archimedean property, not completeness or interchange of limits.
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

variable {E : Average Θ K}

/-- For example, the continuous functions on the circle. -/
structure TestMean (E : Average Θ K) where
  regular : (Θ → K) → Prop
  regular_const : ∀ x : K, regular (fun _ => x)
  add : ∀ {f g}, regular f → regular g → regular (fun t => f t + g t)
  mul : ∀ {f g}, regular f → regular g → regular (fun t => f t * g t)
  conj : ∀ {f}, regular f → regular (fun t => bar (f t))
  inv : ∀ {f}, regular f → (∀ t, f t ≠ 0) → regular (fun t => (f t)⁻¹)
  unital : E.eval (fun _ => 1) = 1
  star : ∀ {f}, regular f → E.eval (fun t => bar (f t)) = bar (E.eval f)
  positive : ∀ {f}, regular f → Squares (E.eval (fun t => sq (f t)))

namespace TestMean
variable (M : TestMean E)

theorem sub {f g : Θ → K} (hf : M.regular f) (hg : M.regular g) :
    M.regular (fun t => f t - g t) := by
  have he : (fun t => f t - g t) = (fun t => f t + (-1)*g t) := by
    funext t
    grind
  rw [he]
  exact M.add hf (M.mul (M.regular_const _) hg)

theorem power {w : Θ → K} (hw : M.regular w) (k : Nat) :
    M.regular (fun t => w t ^ k) := by
  induction k with
  | zero => simp only [Semiring.pow_zero]; exact M.regular_const _
  | succ k ih =>
    simp only [Semiring.pow_succ]
    exact M.mul ih hw

theorem sum (s : List I) (f : Θ → I → K) (h : ∀ i, M.regular (fun t => f t i)) :
    M.regular (fun t => total s (f t)) := by
  induction s with
  | nil => exact M.regular_const 0
  | cons i s ih => exact M.add (h i) ih

theorem variance_bound (L : Readout K R) (f : Θ → K) (hf : M.regular f) :
    L.re (sq (E.eval f)) ≤ L.re (E.eval (fun t => sq (f t))) := by
  have hp := L.pos _ (M.positive (M.sub hf (M.regular_const (E.eval f)))).cone
  rw [avg_variance E M.unital f (M.star hf),L.sub] at hp
  grind

theorem shifted_bound (L : Readout K R) {w f : Θ → K}
    (hw : M.regular w) (hu : ∀ t, sq (w t) = 1) (hf : M.regular f) (k : Nat) :
    L.re (sq (E.eval (fun t => w t^k*f t))) ≤ L.re (E.eval (fun t => sq (f t))) := by
  have he (t : Θ) : sq (w t ^ k) = 1 := by
    induction k with
    | zero => simp only [Semiring.pow_zero,sq,Hermitian.bar_one,Semiring.one_mul]
    | succ k ih => rw [Semiring.pow_succ,sq_mul,ih,hu,Semiring.one_mul]
  have hb := M.variance_bound L _ (M.mul (M.power hw k) hf)
  simpa only [sq_mul,he,Semiring.one_mul] using hb

end TestMean

/-- Only the Archimedean property of the real scalar field is needed. -/
def Arch (R : Type u) [Field R] [LT R] : Prop :=
  ∀ a b : R, 0 < a → ∃ k : Nat, b < (k:R)*a

theorem backward_zero (hR : Arch R) (b : Nat → R) {ρ B : R}
    (hr : ρ < 1) (hn : ∀ k, 0 ≤ b k) (hb : ∀ k, b k ≤ B)
    (he : ∀ k, b k = ρ * b (k+1)) (l : Nat) : b l = 0 := by
  have hi (k : Nat) : b k ≤ b (k+1) := by
    have := mul_nonneg (show 0 ≤ 1-ρ by grind) (hn (k+1))
    have := he k
    grind
  have hm (k : Nat) : b l ≤ b (l+k) := by
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact le_trans ih (hi _)
  have hg (k : Nat) : (k:R)*((1-ρ)*b l) ≤ b (l+k) := by
    induction k with
    | zero => rw [Semiring.natCast_zero,Semiring.zero_mul]; exact hn _
    | succ k ih =>
      rw [Semiring.natCast_succ]
      have := mul_le_mul_of_nonneg_left (hm (k+1)) (show 0 ≤ 1-ρ by grind)
      have := he (l+k)
      rw [Nat.add_succ] at *
      grind
  apply Classical.byContradiction
  intro h
  have hp := hn l
  obtain ⟨k,hk⟩ := hR _ B (mul_pos (show 0 < 1-ρ by grind) (show 0 < b l by grind))
  have := le_trans (hg k) (hb _)
  grind

theorem readout_faithful (L : Readout K R) (x : K) (h : L.re (sq x) = 0) : x = 0 := by
  apply Classical.byContradiction
  intro hn
  have he := L.sq_product x x⁻¹
  rw [Field.mul_inv_cancel hn,h,Semiring.zero_mul,sq,Hermitian.bar_one,Semiring.one_mul,L.one] at he
  grind

def Silent (E : Average Θ K) (w f : Θ → K) : Prop :=
  ∀ k : Nat, E.eval (fun t => w t^k*f t) = 0

omit [Hermitian K] in
theorem Silent.mean {w f : Θ → K} (h : Silent E w f) : E.eval f = 0 := by
  simpa only [Semiring.pow_zero,Semiring.one_mul] using h 0

omit [Hermitian K] in
theorem Silent.scale {w f : Θ → K} (h : Silent E w f) (b : K) :
    Silent E w (fun t => b*f t) := by
  intro k
  have he : (fun t => w t^k*(b*f t)) = (fun t => b*(w t^k*f t)) := by
    funext t
    grind
  rw [he,E.scale,h,Semiring.mul_zero]

omit [Hermitian K] in
theorem Silent.next {w f : Θ → K} (h : Silent E w f) :
    Silent E w (fun t => w t*f t) := by
  intro k
  simpa only [Semiring.pow_succ,Semiring.mul_assoc] using h (k+1)

theorem TestMean.resolve (M : TestMean E) (L : Readout K R) (hR : Arch R)
    {w f : Θ → K} (hw : M.regular w) (hu : ∀ t, sq (w t) = 1) (hf : M.regular f)
    (p : K) (hp : L.re (sq p) < 1)
    (hs : Silent E w (fun t => (1+p*w t)*f t)) : Silent E w f := by
  let a := fun k : Nat => E.eval (fun t => w t^k*f t)
  have hi (k : Nat) : a k + p*a (k+1) = 0 := by
    have eq : (fun t => w t^k*((1+p*w t)*f t)) =
        (fun t => w t^k*f t + p*(w t^(k+1)*f t)) := by
      funext t
      rw [Semiring.pow_succ]
      grind
    have hh := hs k
    rw [eq,E.add,E.scale] at hh
    exact hh
  have he (k : Nat) : L.re (sq (a k)) = L.re (sq p) * L.re (sq (a (k+1))) := by
    have := hi k
    rw [show a k = -(p*a (k+1)) by grind]
    have hn (z : K) : sq (-z) = sq z := by rw [sq,sq,bar_neg]; grind
    rw [hn,L.sq_product]
  intro k
  apply readout_faithful L
  exact backward_zero hR _ hp (fun j => L.pos _ (Hermitian.cone_norm (a j)))
    (M.shifted_bound L hw hu hf) he k

end
end PPT.Inertia

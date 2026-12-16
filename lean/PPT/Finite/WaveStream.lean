import PPT.Finite.WaveSplit

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# One-sided streams

At level k the coefficient is extracted from the remainder at the
lowest frequency, then the stream is shifted by a single even wave.
The two signs can be split without assuming an infinite expansion.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}

structure Stream (A : Angles E) (e : Bool) where
  coeff : Nat → K
  rem : Nat → Θ → K
  regular : ∀ k, A.regular (rem k)
  silent : ∀ k, Silent E (A.w e) (fun t => A.u e t*rem k t)
  shift : ∀ k t, rem k t = A.u e t*coeff k+A.w e t*rem (k+1) t

variable {A : Angles E} {e : Bool} {I : Type}

def emptyStream (A : Angles E) (e : Bool) : Stream A e where
  coeff := fun _ => 0
  rem := fun _ _ => 0
  regular _ := A.regular_const _
  silent _ _ := by simp only [Semiring.mul_zero,E.zero]
  shift _ _ := by grind

omit [Hermitian K] in
theorem silent_add {u f g : Θ → K} (hf : Silent E u f) (hg : Silent E u g) :
    Silent E u (fun t => f t+g t) := by
  intro k
  simp only [Semiring.left_distrib,E.add,hf k,hg k,AddCommMonoid.zero_add]

def sumStream (s : List I) (f : I → Stream A e) : Stream A e where
  coeff k := PPT.total s (fun i => (f i).coeff k)
  rem k t := PPT.total s (fun i => (f i).rem k t)
  regular k := A.toTestMean.sum s _ (fun i => (f i).regular k)
  silent k := by
    induction s with
    | nil => intro l; simp only [PPT.total,List.foldr_nil,Semiring.mul_zero,E.zero]
    | cons i s ih =>
      simp only [PPT.total,List.foldr_cons,Semiring.left_distrib]
      exact silent_add ((f i).silent k) ih
  shift k t := by
    induction s with
    | nil => simp only [PPT.total,List.foldr_nil]; grind
    | cons i s ih =>
      simp only [PPT.total,List.foldr_cons]
      simp only [PPT.total] at ih
      rw [(f i).shift k t,ih]
      grind

def residual (F : ∀ e : Bool, Stream A e) (k : Nat) (t : Θ) :=
  A.w false t^k * (F false).rem k t + A.w true t^k * (F true).rem k t

def powerAt (F : ∀ e : Bool, Stream A e) (k : Nat) :=
  sq ((F false).coeff k)+sq ((F true).coeff k)

theorem residual_regular (F : ∀ e : Bool, Stream A e) (k : Nat) :
    A.regular (residual F k) :=
  A.add (A.mul (A.toTestMean.power (A.regular_w false) k) ((F false).regular k))
    (A.mul (A.toTestMean.power (A.regular_w true) k) ((F true).regular k))

theorem residual_mass (F : ∀ e : Bool, Stream A e) (k : Nat) :
    mass E (residual F k)=powerAt F k+mass E (residual F (k+1)) := by
  let f := F false
  let g := F true
  let mid := fun t => A.w false t^(k+1)*f.rem (k+1) t + A.w true t^k*g.rem k t
  have h₁ : mass E (residual F k) = sq (f.coeff k)+mass E mid := by
    have hh := extract_wave A (e := false) (b := true) (by decide)
      k k (f.coeff k) (f.rem (k+1)) (g.rem k) (f.regular _) (g.regular _) (f.silent _) (g.silent _)
    simp only [← f.shift k] at hh
    exact hh
  have h₂ : mass E mid = sq (g.coeff k)+mass E (residual F (k+1)) := by
    have hh := extract_wave A (e := true) (b := false) (by decide)
      k (k+1) (g.coeff k) (g.rem (k+1)) (f.rem (k+1)) (g.regular _) (f.regular _)
      (g.silent _) (f.silent _)
    simp only [← g.shift k] at hh
    have hm : mid = (fun t => A.w true t^k*g.rem k t + A.w false t^(k+1)*f.rem (k+1) t) := by
      funext t
      unfold mid
      grind
    have hr : residual F (k+1) = (fun t =>
        A.w true t^(k+1)*g.rem (k+1) t + A.w false t^(k+1)*f.rem (k+1) t) := by
      funext t
      change A.w false t^(k+1)*f.rem (k+1) t+A.w true t^(k+1)*g.rem (k+1) t = _
      grind
    rw [hm,hr]
    exact hh
  rw [h₁,h₂]
  unfold powerAt
  rw [Semiring.add_assoc]

end Phase

end
end PPT.Finite

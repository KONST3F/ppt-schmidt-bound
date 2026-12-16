import PPT.Finite.ModeClosure
import PPT.AngularNorm

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Exact extraction of odd angular modes

A positive or negative one-sided remainder can be tested against a
single unit wave. The opposite sign contributes zero at every shift;
successive variance identities give an exact finite orthogonal split.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}

theorem unit_power {w : K} (h : sq w=1) (k : Nat) : sq (w^k)=1 := by
  induction k with
  | zero => rw [Semiring.pow_zero,sq,Hermitian.bar_one,Semiring.one_mul]
  | succ k ih => rw [Semiring.pow_succ,sq_mul,h,ih,Semiring.one_mul]

theorem mass_unit (u f : Θ → K) (h : ∀ t, sq (u t)=1) :
    mass E (fun t => u t*f t)=mass E f := by
  unfold mass
  simp only [sq_mul,h,Semiring.one_mul]

theorem split_projection (M : TestMean E) (u f : Θ → K)
    (hu : M.regular u) (hf : M.regular f)
    (h : ∀ t, sq (u t)=1) (h0 : E.eval (fun t => bar (u t)*f t)=0) (a : K) :
    mass E (fun t => u t*a+f t) = sq a + mass E f := by
  let g := fun t => a+bar (u t)*f t
  have hg : M.regular g := M.add (M.regular_const _) (M.mul (M.conj hu) hf)
  have he : E.eval g=a := by
    unfold g
    rw [E.add,avg_const E M.unital,h0]
    grind
  have hv := avg_variance E M.unital g (M.star hg)
  rw [he] at hv
  have hbar (t : Θ) : sq (bar (u t))=1 := by
    have := h t
    unfold sq at *
    rw [Hermitian.bar_bar]
    grind
  have hg' : (fun t => g t - a)=(fun t => bar (u t)*f t) := by
    funext t
    unfold g
    grind
  change mass E (fun t => g t-a) = mass E g - sq a at hv
  rw [hg',mass_unit _ _ hbar] at hv
  have hh : (fun t => u t*a+f t)=(fun t => u t*g t) := by
    funext t
    have := congrArg (fun y => y*f t) (h t)
    unfold g
    unfold sq at this
    grind
  rw [hh,mass_unit _ _ h]
  grind

variable (A : Angles E) {e b : Bool}

def wave (e : Bool) (k : Nat) (t : Θ) := A.w e t ^ k * A.u e t

theorem wave_unit (e : Bool) (k : Nat) (t : Θ) : sq (wave A e k t)=1 := by
  unfold wave
  rw [sq_mul,unit_power (A.unit_w e t),A.unit_u,Semiring.one_mul]

theorem wave_first (e : Bool) (k : Nat) (t : Θ) :
    bar (wave A e k t) * (A.w e t ^ (k+1)) = A.u e t := by
  have h := unit_power (A.unit_w e t) k
  unfold wave
  rw [Hermitian.bar_mul,Semiring.pow_succ]
  calc
    _ = sq (A.w e t ^ k)*(bar (A.u e t)*A.w e t) := by unfold sq; grind
    _ = A.u e t := by
      rw [h,Semiring.one_mul]
      have := congrArg (fun y => y*A.u e t) (A.unit_u e t)
      unfold Angles.w
      unfold sq at this
      grind

theorem wave_other (he : e≠b) (k l : Nat) (t : Θ) :
    bar (wave A e k t) * (A.w b t ^ l) = A.w b t ^ (k+l) * A.u b t := by
  have hw : bar (A.w e t) = A.w b t := by
    unfold Angles.w
    rw [bar_pow,A.opposite he]
  unfold wave
  rw [Hermitian.bar_mul,bar_pow,hw,A.opposite he,Semiring.pow_add]
  grind

theorem extract_wave (he : e≠b) (k l : Nat) (a : K) (f g : Θ → K)
    (hf : A.regular f) (hg : A.regular g)
    (hs : Silent E (A.w e) (fun t => A.u e t*f t))
    (ht : Silent E (A.w b) (fun t => A.u b t*g t)) :
    mass E (fun t => A.w e t^k * (A.u e t*a + A.w e t*f t) + A.w b t^l*g t) =
       sq a + mass E (fun t => A.w e t^(k+1)*f t + A.w b t^l*g t) := by
  let r := fun t => A.w e t^(k+1)*f t + A.w b t^l*g t
  have hu := A.mul (A.toTestMean.power (A.regular_w e) k) (A.regular_u e)
  have hr : A.regular r := A.add
    (A.mul (A.toTestMean.power (A.regular_w e) (k+1)) hf)
    (A.mul (A.toTestMean.power (A.regular_w b) l) hg)
  have h0 : E.eval (fun t => bar (wave A e k t)*r t)=0 := by
    have hh (t : Θ) : bar (wave A e k t)*r t =
        A.u e t*f t + A.w b t^(k+l)*(A.u b t*g t) := by
      unfold r
      rw [Semiring.left_distrib,← Semiring.mul_assoc,wave_first,
        ← Semiring.mul_assoc _ _ (g t),wave_other A he,Semiring.mul_assoc]
    simp only [hh,E.add,hs.mean,ht (k+l),AddCommMonoid.zero_add]
  have hw : (fun t => A.w e t^k * (A.u e t*a + A.w e t*f t) + A.w b t^l*g t) =
      (fun t => wave A e k t*a+r t) := by
    funext t
    unfold wave r
    rw [Semiring.pow_succ]
    grind
  rw [hw]
  exact split_projection A.toTestMean _ _ hu hr (wave_unit A e k) h0 a

end Phase

end
end PPT.Finite

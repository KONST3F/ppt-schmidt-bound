import PPT.Finite.PhaseAngular

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Projecting the rotated leading row

Only the first two moments of the rotated eigenvalues are needed.
Projection on the sine and cosine row gives the real loss directly,
including the two endpoint eigenvalues.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics
variable {K : Type} [Field K] {Θ : Type}

def projected (c q x z : K) := q*x+c*z

theorem projected_point (x c q r z : K)
    (hr : (c+q*x)*r=1) (hz : z=(q+c*x)*r) :
    (1-x*x)*projected c q (x*r) (z*(x*r)) = 2*x*z-x*x*(1+z*z) := by
  calc
    _ = x*((q+c*x)*r - x*((c+q*x)*r) + z*((c+q*x)*r - x*((q+c*x)*r))) := by
      unfold projected
      grind
    _ = _ := by rw [hr,← hz]; grind

theorem projected_endpoint (x c q r z : K)
    (hr : (c+q*x)*r=1) (hz : z=(q+c*x)*r) (he : x*x=1) :
    projected c q (x*r) (z*(x*r)) = 1 := by
  have hx : z=x := by
    calc
      z = x*((c+q*x)*r) := by rw [hz]; grind
      _ = x := by rw [hr]; grind
  unfold projected
  rw [hx]
  grind

theorem projected_mean (E : Average Θ K) (h1 : E.eval (fun _ => 1)=1)
    (x e : K) (he : e*e=1) (hden : 1+e*x≠0)
    (c q r z : Θ → K) (hr : ∀ t, (c t+q t*x)*r t=1)
    (hz : ∀ t, z t=(q t+c t*x)*r t)
    (hfirst : E.eval z=e) (hsecond : E.eval (fun t => z t*z t)=1) :
    E.eval (fun t => projected (c t) (q t) (x*r t) (z t*(x*r t))) = 1-cayley (e*x) := by
  have key := cayley_den (e*x) hden
  by_cases hx : x*x=1
  · have hf : (fun t => projected (c t) (q t) (x*r t) (z t*(x*r t))) =
        (fun _ => 1) := funext (fun t => projected_endpoint _ _ _ _ _ (hr t) (hz t) hx)
    have hmul := Field.inv_mul_cancel hden
    have H : e*x=1 := by
      have prod : (1+e*x)*(1-e*x)=0 := by grind
      have pp := congrArg (fun y => (1+e*x)⁻¹*y) prod
      simp only [← Semiring.mul_assoc,hmul] at pp
      grind
    rw [hf,h1]
    have hz' : cayley (e*x) = 0 := by
      have hh := congrArg (fun y => (1+e*x)⁻¹*y) key
      rw [← Semiring.mul_assoc,hmul] at hh
      grind
    grind
  have hp := congrArg E.eval (funext (fun t => projected_point x _ _ _ _ (hr t) (hz t)))
  rw [E.scale,avg_sub,E.scale,E.scale,E.add,h1,hfirst,hsecond] at hp
  have heq : (1-x*x)*(1-cayley (e*x)) = 2*x*e-x*x*(1+1) := by
    have hh := congrArg (fun y => (1-e*x)*y) key
    grind
  have hboth := hp.trans heq.symm
  have hn : 1-x*x≠0 := by grind
  have hh := congrArg (fun y => (1-x*x)⁻¹*y) hboth
  rw [← Semiring.mul_assoc,← Semiring.mul_assoc,Field.inv_mul_cancel hn] at hh
  grind


variable [Hermitian K]

theorem projected_variance (E : Average Θ K) (h1 : E.eval (fun _ => 1)=1)
    (u : Θ → K) (hb : E.eval (fun t => bar (u t))=bar (E.eval u)) :
    E.eval (fun t => sq (u t - E.eval u)) =
      E.eval (fun t => sq (u t))-sq (E.eval u) := by
  have hh (t : Θ) : sq (u t - E.eval u) =
      sq (u t) - E.eval u * bar (u t) - bar (E.eval u)*u t + sq (E.eval u) := by
    unfold sq
    rw [bar_sub]
    grind
  simp only [hh,E.add,avg_sub,E.scale,avg_const E h1,hb]
  unfold sq
  grind

/-- Only the centered projection and its orthogonal complement need
positive mean-square. No integrability of arbitrary functions is assumed. -/
def ProjectionTests (E : Average Θ K) (c q x z : Θ → K) : Prop :=
  let u := fun t => projected (c t) (q t) (x t) (z t)
  let v := fun t => projected (q t) (c t) (x t) (z t)
  E.eval (fun t => bar (u t))=bar (E.eval u) ∧
  Squares (E.eval (fun t => sq (u t - E.eval u))) ∧
  Squares (E.eval (fun t => sq (v t)))

theorem projected_square (L : Coordinates K R)
    (E : Average Θ K) (h1 : E.eval (fun _ => 1)=1)
    (c q x z : Θ → K) (hc : ∀ t, bar (c t)=c t)
    (hq : ∀ t, bar (q t)= -q t) (ht : ∀ t, c t*c t-q t*q t=1)
    (h : ProjectionTests E c q x z) :
    (L.re (E.eval (fun t => projected (c t) (q t) (x t) (z t))))^2 ≤
      L.re (E.eval (fun t => sq (x t)+sq (z t))) := by
  let u := fun t => projected (c t) (q t) (x t) (z t)
  let v := fun t => projected (q t) (c t) (x t) (z t)
  obtain ⟨hb,hu,hv⟩ := h
  have ha := L.pos _ hu.cone
  have hm := L.pos _ hv.cone
  rw [projected_variance E h1 u hb,L.toReadout.sub,L.norm] at ha
  have heq : (fun t => sq (x t)+sq (z t)) = (fun t => sq (v t)+sq (u t)) :=
    funext (fun t => rotate_pair (hc t) (hq t) (ht t) _ _)
  rw [heq,E.add,L.add]
  have hs := sq_nonneg (a := L.im (E.eval u))
  change (L.re (E.eval u))^2 ≤ _
  grind

end Phase

end
end PPT.Finite

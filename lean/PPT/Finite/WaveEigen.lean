import PPT.Finite.WaveDecay

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Spectral streams for a single eigenvalue

A resolvent has geometric coefficients. The resolvent times its rotated
eigenvalue has the same coefficients multiplied by the signed frequency.
Both statements use finite recurrences, not termwise differentiation.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}

def frequency (e : Bool) (k : Nat) : K := signK e*(2*(k:K)+1)
def coefficient (e : Bool) (z b : K) (k : Nat) : K :=
  let p := cayley (signK e*z)
  (-p)^k*b*(1+p)

omit [Hermitian K] in
theorem shift_res (b p u w r : K) (h : (1+p*w)*r=(1+p)*u) (k : Nat) :
    (-p)^k*(b*r) = u*((-p)^k*b*(1+p)) + w*((-p)^(k+1)*(b*r)) := by
  rw [Semiring.pow_succ]
  have := congrArg (fun y => (-p)^k*b*y) h
  grind

omit [Hermitian K] in
theorem shift_rot (e : Bool) (b p u w r Z : K) (h : (1+p*w)*r=(1+p)*u)
    (hz : (1+p*w)*Z=signK e*(1-p*w)) (k : Nat) :
    (-p)^k*(Z*(b*r)+(k:K)*(2*signK e*(b*r))) =
      u*(frequency e k*((-p)^k*b*(1+p))) +
      w*((-p)^(k+1)*(Z*(b*r)+(↑(k+1):K)*(2*signK e*(b*r)))) := by
  rw [Semiring.pow_succ,Semiring.natCast_succ]
  have := congrArg (fun y => (-p)^k*b*r*y) hz
  have := congrArg (fun y => (-p)^k*b*frequency e k*y) h
  unfold frequency at *
  grind

variable (A : Angles E) (L : Coordinates K R) {e : Bool} {z : K}

theorem rotation_filter (hz : Angles.Side L e z) (t : Θ) :
    let p := cayley (signK e*z)
    (1+p*A.w e t)*A.rot z t = signK e*(1-p*A.w e t) := by
  let p := cayley (signK e*z)
  have he : (1+signK e*z)*p=1-signK e*z :=
    cayley_den _ (signed_den L _ (signed_positive L e z hz))
  have hr : (1+p*A.w e t)*A.res z t=(1+p)*A.u e t := A.resolvent_relation L hz t
  have hm := A.rotation_relation L hz t
  have hm' := congrArg (fun x => (1+p*A.w e t)*x) hm
  have hr' := congrArg (fun x => (z-signK e)*A.u e t*x) hr
  have h₀ : (z-signK e)*(1+p)= -2*signK e*p := by
    cases e <;> simp only [signK,↓reduceIte] at he ⊢ <;> grind
  have hf := congrArg (fun x => x*A.w e t) h₀
  change (1+p*A.w e t)*A.rot z t = signK e*(1-p*A.w e t)
  unfold Angles.w at *
  grind

def resStream (hR : Arch R) (hz : Angles.Side L e z) (b : K) : Stream A e where
  coeff := coefficient e z b
  rem k t := (-cayley (signK e*z))^k*(b*A.res z t)
  regular _ := A.mul (A.regular_const _) (A.mul (A.regular_const _) (A.regular_res L hz))
  silent k := by
    let d := (-cayley (signK e*z))^k
    have hh (t : Θ) : A.u e t*(d*(b*A.res z t)) = d*(b*(A.u e t*A.res z t)) := by grind
    change Silent E (A.w e) (fun t => A.u e t*(d*(b*A.res z t)))
    simp only [hh]
    exact ((A.silent_res L hR hz).scale b).scale d
  shift k t := shift_res _ _ _ _ _ (A.resolvent_relation L hz t) k

def rotStream (hR : Arch R) (hz : Angles.Side L e z) (b : K) : Stream A e where
  coeff k := frequency e k*coefficient e z b k
  rem k t := (-cayley (signK e*z))^k*(A.rot z t*(b*A.res z t) +
      (k:K)*(2*signK e*(b*A.res z t)))
  regular _ :=
    let hf := A.mul (A.regular_const b) (A.regular_res L hz)
    A.mul (A.regular_const _) (A.add (A.mul (A.regular_rot L hz) hf)
      (A.mul (A.regular_const _) (A.mul (A.regular_const _) hf)))
  silent k := by
    let d := (-cayley (signK e*z))^k
    have hs := A.silent_res L hR hz
    have hu := A.silent_product L hR hz (A.mul (A.regular_u e) (A.regular_res L hz)) hs
    have he (t : Θ) :
        A.u e t*(d*(A.rot z t*(b*A.res z t)+(k:K)*(2*signK e*(b*A.res z t)))) =
          d*b*((A.rot z t-signK e)*(A.u e t*A.res z t)) +
          d*b*frequency e k*(A.u e t*A.res z t) := by
      unfold frequency
      grind
    change Silent E (A.w e) (fun t => A.u e t*(d*(A.rot z t*(b*A.res z t)+
      (k:K)*(2*signK e*(b*A.res z t)))))
    simp only [he]
    exact silent_add (hu.scale _) (hs.scale _)
  shift k t := shift_rot _ _ _ _ _ _ _ (A.resolvent_relation L hz t) (rotation_filter A L hz t) k

theorem rotated_decay (hR : Arch R) (hz : Angles.Side L e z) (b : K) :
    Decays L.toReadout E (rotStream A L hR hz b).rem := by
  have hp := signed_cayley L _ (signed_positive L e z hz)
  have hn : L.re (sq (-cayley (signK e*z))) < 1 := by
    rw [sq,bar_neg]
    unfold sq at hp
    rwa [show (-cayley (signK e*z))*(-bar (cayley (signK e*z))) =
      cayley (signK e*z)*bar (cayley (signK e*z)) by grind]
  have hf := A.mul (A.regular_const b) (A.regular_res L hz)
  exact decays_geometric A.toTestMean _ hn _ _ (A.mul (A.regular_rot L hz) hf)
    (A.mul (A.regular_const _) hf)

end Phase

end
end PPT.Finite

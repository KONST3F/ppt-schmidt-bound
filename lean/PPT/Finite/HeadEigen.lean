import PPT.Finite.HeadStreamCore

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}

def headFirst (A : Angles E) (L : Coordinates K R) (hR : Arch R) {e : Bool} {z : K}
    (hz : Angles.Side L e z) : Stream A e := resStream A L hR hz (z-signK e)

def headSecond (A : Angles E) (L : Coordinates K R) (hR : Arch R) {e : Bool} {z : K}
    (hz : Angles.Side L e z) : Stream A e :=
  addStream (rotStream A L hR hz (z-signK e)) (resStream A L hR hz (signK e*(z-signK e)))

variable (A : Angles E) (L : Coordinates K R) (hR : Arch R) {e : Bool} {z : K}
variable (hz : Angles.Side L e z)

theorem head_exact_relation : headRelated (headFirst A L hR hz) (headSecond A L hR hz) := by
  intro j
  unfold headFirst headSecond addStream rotStream resStream headFreq frequency
  unfold coefficient
  grind

theorem head_first_coeff :
    (headFirst A L hR hz).coeff 0 = -2*signK e*cayley (signK e*z) := by
  let p := cayley (signK e*z)
  have he : (1+signK e*z)*p=1-signK e*z :=
    cayley_den _ (signed_den L _ (signed_positive L e z hz))
  change (-p)^0*(z-signK e)*(1+p)= -2*signK e*p
  rw [Semiring.pow_zero,Semiring.one_mul]
  cases e <;> simp only [signK,↓reduceIte] at he ⊢ <;> grind

theorem head_first_point (t : Θ) :
    A.u e t*(headFirst A L hR hz).rem 0 t=A.rot z t-signK e := by
  change A.u e t*((-cayley (signK e*z))^0*((z-signK e)*A.res z t))=_
  rw [Semiring.pow_zero,Semiring.one_mul]
  have h := A.rotation_relation L hz t
  grind

theorem head_second_point (t : Θ) :
    A.u e t*(headSecond A L hR hz).rem 0 t=A.rot z t*A.rot z t-1 := by
  have hh := head_first_point A L hR hz t
  have h : signK (K := K) e*signK e=1 := by
    cases e <;> simp only [signK,↓reduceIte] <;> grind
  change A.u e t*((-cayley (signK e*z))^0*(A.rot z t*((z-signK e)*A.res z t)+
    ((0:Nat):K)*(2*signK e*((z-signK e)*A.res z t)))+
    (-cayley (signK e*z))^0*((signK e*(z-signK e))*A.res z t))=_
  change A.u e t*((-cayley (signK e*z))^0*((z-signK e)*A.res z t))=_ at hh
  simp only [Semiring.pow_zero,Semiring.one_mul,Semiring.natCast_zero,Semiring.zero_mul,AddCommMonoid.add_zero] at ⊢ hh
  grind

theorem res_decay (b : K) : Decays L.toReadout E (resStream A L hR hz b).rem := by
  have hp := signed_cayley L _ (signed_positive L e z hz)
  have hn : L.re (sq (-cayley (signK e*z))) < 1 := by
    rw [sq,bar_neg]
    unfold sq at hp
    rwa [show (-cayley (signK e*z))*(-bar (cayley (signK e*z))) =
      cayley (signK e*z)*bar (cayley (signK e*z)) by grind]
  have h := decays_geometric A.toTestMean _ hn
    (fun t => b*A.res z t) (fun _ => 0)
    (A.mul (A.regular_const _) (A.regular_res L hz)) (A.regular_const _)
  simp only [Semiring.mul_zero,AddCommMonoid.add_zero] at h
  exact h

theorem head_first_decay : Decays L.toReadout E (headFirst A L hR hz).rem :=
  res_decay A L hR hz _

theorem head_second_decay : Decays L.toReadout E (headSecond A L hR hz).rem :=
  Decays.add A.toTestMean ((rotStream A L hR hz _).regular) ((resStream A L hR hz _).regular)
    (rotated_decay A L hR hz _) (res_decay A L hR hz _)

theorem head_first_ratio :
    let p := cayley (signK e*z)
    (1-L.re (sq p))*L.re (mass E ((headFirst A L hR hz).rem 0))=4*L.re (sq p) := by
  let p := cayley (signK e*z)
  let F := headFirst A L hR hz
  have hA := stream_step F 0
  have hB (t : Θ) : F.rem 1 t = -p*F.rem 0 t := by
    simp only [F,headFirst,resStream,p,Semiring.pow_zero,Semiring.one_mul,Semiring.pow_one]
  rw [show F.rem 1 = (fun t => -p*F.rem 0 t) from funext hB] at hA
  have h := congrArg L.re hA
  rw [L.add,mass_factor,show F.coeff 0 = _ from head_first_coeff A L hR hz] at h
  have hsign : sq (signK (K := K) e)=1 := by
    rw [sq,sign_bar]
    cases e <;> simp only [signK,↓reduceIte] <;> grind
  change (1-L.re (sq p))*L.re (mass E (F.rem 0))=4*L.re (sq p)
  have hh (t : K) : sq (-t)=sq t := by rw [sq,bar_neg]; unfold sq; grind
  have h4 : L.re (sq (-2:K)) = (4:R) := by
    rw [show (-2:K)= -(2:K) by grind,hh,sq]
    have h2 := (Squares.natural (K:=K) 2).real
    have ht : (↑(2:Nat):K)=2 := by rw [show (2:Nat)=1+1 by rfl,Semiring.natCast_add,Semiring.natCast_one]; grind
    rw [← ht,h2,L.real_mul _ _ h2,L.natural]
    have ht' : (↑(2:Nat):R)=2 := by rw [show (2:Nat)=1+1 by rfl,Semiring.natCast_add,Semiring.natCast_one]; grind
    rw [ht']
    grind
  rw [hh,sq_mul,sq_mul,hsign,Semiring.mul_one,L.real_mul _ _ (Squares.norm _).real,h4] at h
  grind

end Phase

end
end PPT.Finite

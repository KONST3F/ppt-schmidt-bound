import PPT.Finite.CircleCoordinates

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Algebraic parametrization of an off-centre disk

The parameter is a rational expression with a single pole outside the
unit disk. Its constant term vanishes, and its derivative is rho/R.
The circle equation gives the mean-square radius exactly.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
open Roots (root)
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}
variable (L : Coordinates K R) (hL : Complete L)
variable [Roots R] (o : K) (ρ : R)

def N2 (x : K) : R := L.re (sq x)
def rad := root (ρ+N2 L o)
def rr : K := scalarOf L hL (rad L o ρ)
def rhoK : K := scalarOf L hL ρ
def pole : K := -(bar o*(rr L hL o ρ)⁻¹)
def scaleK : K := rhoK L hL ρ*(rr L hL o ρ)⁻¹
def diskParam : CircleRat K :=
  .mul (.constant (scaleK L hL o ρ)) (.mul .var (.linInv (pole L hL o ρ)))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem n2_nn (x : K) : 0 ≤ N2 L x := L.pos _ (Hermitian.cone_norm x)
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem n2_one : N2 L (1:K)=1 := by unfold N2 sq; rw [Hermitian.bar_one,Semiring.one_mul,L.one]
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem n2_mul (x y : K) : N2 L (x*y)=N2 L x*N2 L y := L.sq_product x y
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem n2_bar (x : K) : N2 L (bar x)=N2 L x := by unfold N2 sq; rw [Hermitian.bar_bar,CommSemiring.mul_comm]
omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem n2_neg (x : K) : N2 L (-x)=N2 L x := by
  have h : sq (-x)=sq x := by unfold sq; rw [bar_neg]; grind
  unfold N2
  rw [h]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Roots R] in
theorem scalar_n2 (x : R) : N2 L (scalarOf L hL x)=x^2 := by
  unfold N2 scalarOf
  rw [L.norm,pairOf_re,pairOf_im]
  grind

omit [Roots R] in
theorem scalar_sq (x : K) : sq x = scalarOf L hL (N2 L x) := by
  apply read_injective L
  have he := (Squares.norm x).real
  have hi := im_bar L (sq x)
  rw [he] at hi
  simp only [read,scalarOf,pairOf_re,pairOf_im,N2,C.mk.injEq]
  exact ⟨trivial,by grind⟩

variable (hρ : 0 < ρ)

include hρ in
theorem rad_square : (rad L o ρ)^2=ρ+N2 L o :=
  Roots.sq _ (by have := n2_nn L o; grind)

include hρ in
theorem rad_pos : 0 < rad L o ρ := by
  have hp := Roots.nn (ρ+N2 L o)
  have he := rad_square L o ρ hρ
  have := n2_nn L o
  change _ ≤ rad L o ρ at hp
  grind

include hρ in
theorem rr_ne : rr L hL o ρ≠0 := by
  intro hn
  have h := congrArg L.re hn
  simp only [rr,scalarOf,pairOf_re,L.toReadout.zero] at h
  have := rad_pos L o ρ hρ
  grind

include hρ in
theorem radius_ksq : rr L hL o ρ*rr L hL o ρ = rhoK L hL ρ + sq o := by
  change scalarOf L hL (rad L o ρ) * scalarOf L hL (rad L o ρ)=_
  unfold rhoK
  rw [scalar_mul,← Semiring.pow_two,rad_square L o ρ hρ,scalar_sq L hL o,scalar_add L hL ρ (N2 L o)]
 
include hρ in
theorem pole_small : N2 L (pole L hL o ρ)<1 := by
  have hp := n2_nn L o
  have hr := n2_mul L (rr L hL o ρ) (rr L hL o ρ)⁻¹
  rw [Field.mul_inv_cancel (rr_ne L hL o ρ hρ),n2_one] at hr
  have hq : N2 L (rr L hL o ρ)=ρ+N2 L o := by
    rw [rr,scalar_n2,rad_square L o ρ hρ]
  have ht := n2_nn L (rr L hL o ρ)⁻¹
  unfold pole
  rw [n2_neg,n2_mul,n2_bar]
  rw [hq] at hr
  apply Classical.byContradiction
  intro h
  have hI : 0 < N2 L (rr L hL o ρ)⁻¹ := by grind
  have := mul_pos hρ hI
  grind

include hρ in
theorem disk_good : CircleRat.Good L.toReadout (diskParam L hL o ρ) :=
  ⟨trivial,trivial,pole_small L hL o ρ hρ⟩

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem disk_val (w : K) :
    CircleRat.val w (diskParam L hL o ρ) = scaleK L hL o ρ*(w*(1+pole L hL o ρ*w)⁻¹) := rfl

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem disk_zero : CircleRat.val 0 (diskParam L hL o ρ)=0 := by
  rw [disk_val,Semiring.zero_mul,Semiring.mul_zero]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem disk_deriv : CircleRat.deriv (diskParam L hL o ρ)=scaleK L hL o ρ := by
  unfold diskParam
  simp only [CircleRat.deriv,CircleRat.val,Semiring.mul_zero,AddCommMonoid.add_zero,
    Field.inv_one,Semiring.one_mul]
  grind

include hρ in
theorem chart_denom (w : K) (hw : N2 L w≤1) :
    1+pole L hL o ρ*w ≠0 := by
  intro he
  have ht : pole L hL o ρ*w= -1 := by grind
  have h := congrArg (N2 L) ht
  rw [n2_neg,n2_one,n2_mul] at h
  have hf := mul_le_mul_of_nonneg_left hw (n2_nn L (pole L hL o ρ))
  have := pole_small L hL o ρ hρ
  grind

include hρ in
theorem chart_geometry (w : K) (hw : N2 L w≤1) :
    let r := CircleRat.val w (diskParam L hL o ρ)
    let v := 1+pole L hL o ρ*w
    N2 L (r-o)*N2 L v - (rad L o ρ)^2*N2 L v = ρ*(N2 L w-1) := by
  let a := rr L hL o ρ
  let b := rhoK L hL ρ
  let z := CircleRat.val w (diskParam L hL o ρ)
  let v := 1+pole L hL o ρ*w
  have ha : bar a=a := scalar_real L hL _
  have hb : bar b=b := scalar_real L hL _
  have hv : v ≠ 0 := chart_denom L hL o ρ hρ w hw
  have hav := Field.mul_inv_cancel (rr_ne L hL o ρ hρ)
  change a*a⁻¹=1 at hav
  have he : a*a = b+sq o := radius_ksq L hL o ρ hρ
  have hz : (z-o)*v = a*w-o := by
    have hc := Field.mul_inv_cancel hv
    have h' := congrArg (fun y => (a⁻¹*w)*y) he
    have zval : z=b*a⁻¹*(w*v⁻¹) := disk_val L hL o ρ w
    have vval : v = 1-bar o*a⁻¹*w := by unfold v pole; grind
    unfold sq at he h'
    grind
  have hq : sq ((z-o)*v) - (a*a)*sq v = b*(sq w-1) := by
    rw [hz]
    have vval : v = 1-bar o*a⁻¹*w := by unfold v pole; grind
    rw [vval]
    unfold sq at *
    rw [bar_sub,Hermitian.bar_mul,ha,bar_sub,Hermitian.bar_one,Hermitian.bar_mul,
      Hermitian.bar_mul,Hermitian.bar_bar,bar_inv,ha]
    · have h' := congrArg (fun y => a⁻¹*bar w*y) hav
      have h'' := congrArg (fun y => a⁻¹*y) hav
      grind
    · exact rr_ne L hL o ρ hρ
  have hq' := congrArg L.re hq
  rw [L.toReadout.sub,L.sq_product,L.real_mul _ _ (by rw [Hermitian.bar_mul,ha]),
    L.real_mul _ _ hb,L.toReadout.sub,L.one,L.real_mul _ _ ha] at hq'
  change N2 L (z-o)*N2 L v - (L.re a*L.re a)*N2 L v = L.re b*(N2 L w-1) at hq'
  simpa only [a,b,rr,rhoK,scalarOf,pairOf_re,Semiring.pow_two] using hq'

include hρ in
theorem chart_le (w : K) (hw : N2 L w≤1) :
    N2 L (CircleRat.val w (diskParam L hL o ρ)-o) ≤ (rad L o ρ)^2 := by
  have h := chart_geometry L hL o ρ hρ w hw
  let v := 1+pole L hL o ρ*w
  have hv := n2_nn L v
  have hp : 0 < N2 L v := by
    by_cases hz : N2 L v=0
    · exact False.elim ((chart_denom L hL o ρ hρ w hw) (readout_faithful L.toReadout v hz))
    · grind
  rw [← mul_le_mul_iff_of_pos_right hp]
  have := mul_nonneg (show 0 ≤ ρ by grind) (show 0 ≤ 1-N2 L w by grind)
  grind

include hρ in
theorem chart_eq (w : K) (hw : N2 L w=1) :
    sq (CircleRat.val w (diskParam L hL o ρ)-o) =
      rr L hL o ρ * rr L hL o ρ := by
  have h := chart_geometry L hL o ρ hρ w (by grind)
  change N2 L (CircleRat.val w (diskParam L hL o ρ)-o)*_ - _ = _ at h
  let v := 1+pole L hL o ρ*w
  have hn := chart_denom L hL o ρ hρ w (by grind)
  have hv : N2 L v≠0 := fun h => hn (readout_faithful L.toReadout _ h)
  have hi := Field.mul_inv_cancel hv
  have hh := congrArg (fun y : R => y*(N2 L v)⁻¹) h
  change _ * N2 L v - (rad L o ρ)^2*N2 L v = ρ*(N2 L w-1) at h
  have hs : N2 L (CircleRat.val w (diskParam L hL o ρ)-o)=(rad L o ρ)^2 := by
    rw [hw] at h
    grind
  rw [scalar_sq L hL,hs,Semiring.pow_two,← scalar_mul]
  rfl

include hρ in
theorem chart_zero_test (w : K) (hw : N2 L w=1) :
    let r := CircleRat.val w (diskParam L hL o ρ)
    N2 L r-ρ = L.re (2*bar o*r) := by
  let r := CircleRat.val w (diskParam L hL o ρ)
  have he := chart_eq L hL o ρ hρ w hw
  change sq (r-o) = _ at he
  rw [radius_ksq L hL o ρ hρ] at he
  have hh : sq (r-o)=sq r+sq o-(bar o*r+bar (bar o*r)) := by
    unfold sq
    rw [bar_sub,Hermitian.bar_mul,Hermitian.bar_bar]
    grind
  rw [hh] at he
  have hu := congrArg L.re he
  simp only [L.add,L.toReadout.sub,re_bar L,rhoK,scalarOf,pairOf_re] at hu
  change N2 L r + N2 L o - (L.re (bar o*r)+L.re (bar o*r)) = ρ+N2 L o at hu
  change N2 L r-ρ = _
  rw [show (2:K)*bar o*r=bar o*r+bar o*r by grind,L.add]
  grind

include hρ in
theorem chart_on (c e Q : R) (w : K) (hw : N2 L w≤1) :
    let o := pairOf L hL (c/Q) (-e/Q)
    let r := CircleRat.val w (diskParam L hL o ρ)
    Geometry.onChart (L.re r) (L.im r) c e Q ρ := by
  let o' := pairOf L hL (c/Q) (-e/Q)
  let r := CircleRat.val w (diskParam L hL o' ρ)
  have le' := chart_le L hL o' ρ hρ w hw
  rw [rad_square L o' ρ hρ] at le'
  change N2 L (r-o') ≤ ρ+N2 L o' at le'
  unfold N2 o' at le'
  simp only [L.norm,L.toReadout.sub,im_sub,pairOf_re,pairOf_im] at le'
  change Geometry.onChart (L.re r) (L.im r) c e Q ρ
  unfold Geometry.onChart Geometry.sqNorm
  have he : -e/Q= -(e/Q) := by simp only [Field.div_eq_mul_inv]; grind
  rw [he] at le'
  grind

end Phase

end
end PPT.Finite

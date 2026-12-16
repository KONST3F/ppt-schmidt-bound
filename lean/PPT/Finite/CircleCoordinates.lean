import PPT.Finite.CircleMoments

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Coordinate realization and conjugation

Readout coordinates identify the abstract scalar field with the
usual pair-of-reals arithmetic. The canonical real embedding is
obtained by prescribing zero imaginary part.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K]
variable (L : Coordinates K R)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem im_sub (x y : K) : L.im (x-y)=L.im x-L.im y := by
  have t := L.im_add (x-y) y
  rw [show x-y+y=x by grind] at t
  grind

theorem im_one : L.im 1 = 0 := by
  have h := L.norm (1:K)
  rw [sq,Hermitian.bar_one,Semiring.one_mul,L.one] at h
  by_cases hn : L.im 1=0
  · exact hn
  · have := sq_pos hn
    grind

theorem re_bar (x : K) : L.re (bar x)=L.re x := by
  have h₀ := L.norm (1+x)
  rw [show sq (1+x)=1+x+bar x+sq x by unfold sq; rw [Hermitian.bar_add,Hermitian.bar_one]; grind] at h₀
  simp only [L.add,L.one,L.im_add,im_one L,L.norm] at h₀
  grind

theorem im_bar (x : K) : L.im (bar x)= -L.im x := by
  have hh : sq (bar x)=sq x := by unfold sq; rw [Hermitian.bar_bar]; grind
  have h := L.norm (bar x)
  rw [hh,L.norm,re_bar] at h
  have h' := re_product L x (bar x)
  change L.re (sq x) = _ at h'
  rw [L.norm,re_bar] at h'
  by_cases hz : L.im x=0
  · by_cases hv : L.im (bar x)=0
    · grind
    · have := sq_pos hv
      grind
  · have hb := congrArg (fun r : R => r * (L.im x)⁻¹) h'
    have hc := Field.mul_inv_cancel hz
    grind
 
theorem read_conjugate (x : K) : read L (bar x) = ⟨L.re x,-L.im x⟩ := by
  rw [show read L (bar x) = ⟨L.re (bar x), L.im (bar x)⟩ from rfl, re_bar,im_bar]

theorem read_injective : Function.Injective (read L) := by
  intro x y h
  have r : L.re x=L.re y := congrArg C.re h
  have i : L.im x=L.im y := congrArg C.im h
  have t := L.norm (x-y)
  rw [L.toReadout.sub,im_sub,r,i] at t
  have tt : L.re (sq (x-y))=0 := by grind
  have ht := readout_faithful L.toReadout _ tt
  grind

def pairOf (h : Complete L) (x y : R) : K := Classical.choose (h ⟨x,y⟩)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem read_pairOf (h : Complete L) (x y : R) : read L (pairOf L h x y) = ⟨x,y⟩ :=
  Classical.choose_spec (h ⟨x,y⟩)

def scalarOf (h : Complete L) (x : R) : K := pairOf L h x 0

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pairOf_re (h : Complete L) (x y : R) : L.re (pairOf L h x y) = x :=
  congrArg C.re (read_pairOf L h x y)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pairOf_im (h : Complete L) (x y : R) : L.im (pairOf L h x y) = y :=
  congrArg C.im (read_pairOf L h x y)

theorem scalar_real (h : Complete L) (x : R) : bar (scalarOf L h x) = scalarOf L h x := by
  apply read_injective L
  rw [read_conjugate,scalarOf,read_pairOf]
  simp only [pairOf_re,pairOf_im]; grind

theorem scalar_mul (h : Complete L) (x y : R) :
    scalarOf L h x * scalarOf L h y = scalarOf L h (x*y) := by
  apply read_injective L
  simp only [scalarOf,read_product L h,read_pairOf,times,Semiring.zero_mul,Semiring.mul_zero,
    AddCommMonoid.zero_add]
  grind

theorem scalar_add (h : Complete L) (x y : R) :
    scalarOf L h x + scalarOf L h y = scalarOf L h (x+y) := by
  apply read_injective L
  simp only [scalarOf,read_add,read_pairOf,plus,AddCommMonoid.zero_add]

theorem scalar_zero (h : Complete L) : scalarOf L h 0 = 0 := by
  apply read_injective L
  rw [scalarOf,read_pairOf,read_zero]
  rfl

theorem scalar_one (h : Complete L) : scalarOf L h 1 = 1 := by
  apply read_injective L
  rw [scalarOf,read_pairOf]
  simp only [read,L.one,im_one L]

theorem scalar_inv (h : Complete L) {x : R} (hx : x≠0) :
    (scalarOf L h x)⁻¹ = scalarOf L h x⁻¹ := by
  have he := Field.mul_inv_cancel (a := x) hx
  have hv := congrArg (scalarOf L h) he
  rw [← scalar_mul,scalar_one] at hv
  have hn : scalarOf L h x≠0 := by
    intro ht
    have := congrArg L.re ht
    simp only [scalarOf,pairOf_re,L.toReadout.zero] at this
    contradiction
  have hh := Field.mul_inv_cancel (a := scalarOf L h x) hn
  have hi := congrArg (fun y => (scalarOf L h x)⁻¹ * y) hv
  grind

end Phase

end
end PPT.Finite

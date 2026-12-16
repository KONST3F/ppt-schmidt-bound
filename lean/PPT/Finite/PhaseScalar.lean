import PPT.Finite.PhaseCharts

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Scalar realization of complex coordinates

Polarizing the real square identity determines the real part of a
product. An element with coordinates (0,1) then determines its imaginary
part as well; no multiplicative rule for imaginary parts is assumed.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
variable {K : Type} [Field K] [Hermitian K] {n m : Nat}

def read (L : Coordinates K R) (z : K) : C R := ⟨L.re z,L.im z⟩
def Complete (L : Coordinates K R) : Prop := ∀ p : C R, ∃ z : K, read L z = p

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem read_zero (L : Coordinates K R) : read L 0 = zero := by
  simp only [read,L.toReadout.zero,L.im_zero,zero]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem read_add (L : Coordinates K R) (x y : K) :
    read L (x+y)=plus (read L x) (read L y) := by
  simp only [read,L.add,L.im_add,plus]

theorem re_product (L : Coordinates K R) (x y : K) :
    L.re (x*y)=L.re x*L.re y-L.im x*L.im y := by
  have h := L.second (x+y)
  rw [show (x+y)*(x+y) = x*x+x*y+x*y+y*y by grind] at h
  simp only [L.add,L.im_add,L.second] at h
  grind

theorem read_product (L : Coordinates K R) (h : Complete L) (x y : K) :
    read L (x*y) = times (read L x) (read L y) := by
  obtain ⟨e,he⟩ := h ⟨0,1⟩
  simp only [read,C.mk.injEq] at he
  have he2 : L.re (e*e) = -1 := by rw [L.second]; grind
  have hi2 : L.im (e*e)=0 := by
    have hh := L.toReadout.sq_product e e
    simp only [L.norm,he2,he.1,he.2] at hh
    by_cases hz : L.im (e*e)=0
    · exact hz
    · have := sq_pos hz
      grind
  have hmul (a : K) : L.im (e*a)=L.re a := by
    have heq := congrArg L.re (Semiring.mul_assoc e e a)
    rw [re_product L (e*e) a,re_product L e (e*a)] at heq
    grind
  have heq := congrArg L.re (Semiring.mul_assoc e x y)
  rw [re_product L (e*x) y,re_product L e (x*y),hmul,re_product L e x] at heq
  simp only [read,times,C.mk.injEq]
  exact ⟨re_product _ _ _,by grind⟩

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem read_norm (L : Coordinates K R) (x : K) : L.re (sq x) = norm (read L x) :=
  L.norm x

end Phase

end
end PPT.Finite

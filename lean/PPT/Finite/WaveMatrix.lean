import PPT.Finite.WaveFamily

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Parseval estimate for the actual rotated trace pencil

The only remaining test for (15) is a boundary support condition
on the primitive of the shifted spectral family. The coefficients in
that condition are determined here by the original matrix data.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {n m : Nat}

def diagonalWeights (V W B : Matrix n K) (i : Fin n) :=
  (mul (Frame.fin n) W (mul (Frame.fin n) B V)) i i

omit [Hermitian K] in
theorem weighted_center (V W B : Matrix n K) (r : Fin n → K) :
    center (similar V W r) B = PPT.total (List.finRange n) (fun i => diagonalWeights V W B i * r i) := by
  unfold center similar
  rw [PPT.Trace.mul_assoc,tr_cycle,PPT.Trace.mul_assoc,PPT.Trace.mul_assoc,tr_cycle]
  unfold tr
  apply congrArg (PPT.total _)
  funext i
  rw [diagonal_right]
  rfl

variable [Roots R] (H : BalancedInput K R Θ n m) (A : Angles H.E)

def matrixModes (B : Matrix n K) :=
  spectrumModes H.coord (List.finRange n) H.side H.z (diagonalWeights H.V H.W B)

theorem matrix_parseval (hR : Arch R) (hd : 6 ≤ n)
    (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹) (B : Matrix n K) (M : R)
    (hm : ∀ N, combined N (matrixModes H B) ≤ M) :
    mixedPayoff H.coord H.E H.A (product H.A (H.turn A.c A.q)) B*(n:R)^2 ≤ M := by
  let b := diagonalWeights H.V H.W B
  have ha (t : Θ) : center (H.A t) B = PPT.total (List.finRange n) (fun i => b i*A.res (H.z i) t) := by
    rw [show H.A t = similar H.V H.W (H.r t) from H.common t,weighted_center]
    simp only [hr,Angles.res]
    rfl
  have hz (t : Θ) : center (product H.A (H.turn A.c A.q) t) B =
      PPT.total (List.finRange n) (fun i => A.rot (H.z i) t*(b i*A.res (H.z i) t)) := by
    unfold product BalancedInput.turn
    rw [show H.A t = similar H.V H.W (H.r t) from H.common t,similar_product _ _ H.inverse,weighted_center]
    apply congrArg (PPT.total _)
    funext i
    unfold BalancedInput.rotatedValue Angles.rot Angles.res b
    rw [hr]
    grind
  have h := spectral_parseval A H.coord hR (List.finRange n) H.side H.z b (H.sides hd) M hm
  unfold mixedPayoff meanSquare
  simp only [ha,hz]
  unfold TestMean.mass at h
  have he := (PPT.Finite.reciprocal (PPT.Finite.six (R:=R) hd)).1
  have hh (x : R) : (1/(n:R))^2*x*(n:R)^2=x := by
    have := congrArg (fun y => y^2*x) he
    grind
  rw [hh]
  exact h

def PrimitiveBoundary : Prop :=
  ∀ B, Tail H.coord H.Y B → ∀ c e Q ρ : R, 0 < ρ → 0 < Q →
    (∀ r : K, Geometry.onChart (H.coord.re r) (H.coord.im r) c e Q ρ →
      ∀ z, HasEigenvalue (shifted (H.Y 0) B r) z → H.coord.re z ≠ 0) →
    CauchySupport H.coord (H.Y 0) B (matrixModes H B) c e Q ρ

theorem finite_boundary_exclusion (hR : Arch R) (hd : 6 ≤ n) (hd' : n ≤ 31)
    (hcoord : Complete H.coord) (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹)
    (hh : HeadTest H (H.turn A.c A.q)) (hw : RestTest H)
    (hdet : DeterminantTest H (H.mixed (H.turn A.c A.q) - 17/10*H.tail))
    (hm : PrimitiveBoundary H) : False :=
  finite_band_exclusion H A hR hd hd' hcoord hr hh hw hdet
    (fun B hB => ⟨matrixModes H B, matrix_parseval H A hR hd hr B, hm B hB⟩)

end Phase

end
end PPT.Finite

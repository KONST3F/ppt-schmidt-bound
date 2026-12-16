import PPT.Finite.PhaseSpectrum

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Trace identities on a shifted pencil

Both the upper defect estimate (14) and the odd-dimensional lower
bound apply to every supported tail direction, not just matrix columns.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
variable {K : Type} [Field K] [Hermitian K] {n m : Nat}

def shifted (D B : Matrix n K) (r : K) := add D (smul r B)

omit [Hermitian K] in
theorem shifted_square (D B : Matrix n K) (r : K) :
    traceSq (shifted D B r)=traceSq D+r*center D B+r*center D B+traceSq (smul r B) := by
  unfold shifted traceSq center
  rw [add_mul,mul_add,mul_add,tr_add,tr_add,tr_add,tr_cycle _ (smul r B) D,mul_smul,tr_smul]
  grind

theorem shifted_real (L : Coordinates K R) (D B : Matrix n K) (r : K) :
    L.re (tr (Frame.fin n) (shifted D B r)) = L.re (tr (Frame.fin n) D)+
      Geometry.direction (L.re r) (L.im r)
        (L.re (tr (Frame.fin n) B)) (L.im (tr (Frame.fin n) B)) := by
  unfold shifted
  rw [tr_add,tr_smul,L.add,re_product]
  rfl

theorem loss_formula (L : Coordinates K R) (D B : Matrix n K) (r : K) :
    loss L (shifted D B r) (1+L.re (sq r)) =
      PPT.Inertia.defect L D + (n:R)*L.re (sq r) -
        2*Geometry.direction (L.re r) (L.im r) (L.re (center D B)) (L.im (center D B)) -
        L.re (traceSq (smul r B)) := by
  unfold loss PPT.Inertia.defect Geometry.direction
  rw [shifted_square,L.add,L.add,L.add,re_product]
  grind

variable {L : Coordinates K R} {Y : Fin (m+1) → Matrix n K} {B : Matrix n K}

theorem Tail.loss_upper (h : Tail L Y B) (disk : DiskTest Y) (alg : EigenvalueExists K)
    (r : K) :
    loss L (shifted (Y 0) B r) (1+L.re (sq r)) ≤
      PPT.Inertia.defect L (Y 0) + 2*(n:R)*L.re (sq r) -
        2*Geometry.direction (L.re r) (L.im r)
          (L.re (center (Y 0) B)) (L.im (center (Y 0) B)) := by
  have := (square_bounds L alg (A := smul r B) (τ := L.re (sq r)) (h.scaled_disk disk r)).1
  rw [loss_formula]
  grind

variable [Roots R]

theorem Tail.odd_bound (h : Tail L Y B) (disk : DiskTest Y) (alg : EigenvalueExists K)
    (hn : n%2=1) (r : K) :
    1+L.re (sq r) -
      (L.re (tr (Frame.fin n) (Y 0))+Geometry.direction (L.re r) (L.im r)
        (L.re (tr (Frame.fin n) B)) (L.im (tr (Frame.fin n) B)))^2 ≤
      PPT.Inertia.defect L (Y 0) + 2*(n:R)*L.re (sq r) -
        2*Geometry.direction (L.re r) (L.im r)
          (L.re (center (Y 0) B)) (L.im (center (Y 0) B)) := by
  have h0 : 0 ≤ L.re (sq r) := L.pos _ (Hermitian.cone_norm _)
  have he := odd_loss L alg (A := shifted (Y 0) B r) (τ := 1+L.re (sq r))
      (h.disk disk r) (by grind) hn
  rw [shifted_real] at he
  exact le_trans he (h.loss_upper disk alg r)

theorem odd_chart_input (hc : Complete L) (disk : DiskTest Y) (alg : EigenvalueExists K)
    (hn : n%2=1) (i : Fin (m+1)) (hi : i ∈ (List.finRange m).map Fin.succ) (u v : R) :
    1+Geometry.sqNorm u v-
      (L.re (tr (Frame.fin n) (Y 0)) +
       Geometry.direction u v (traceValue L Y i).re (traceValue L Y i).im)^2 ≤
    PPT.Inertia.defect L (Y 0)+2*(n:R)*Geometry.sqNorm u v-
      2*Geometry.direction u v (centerValue L Y i).re (centerValue L Y i).im := by
  obtain ⟨r,hr⟩ := hc ⟨u,v⟩
  simp only [read,C.mk.injEq] at hr
  have hh := (tail_matrix L Y i hi).odd_bound disk alg hn r
  rw [L.norm,hr.1,hr.2] at hh
  exact hh

end Phase

end
end PPT.Finite

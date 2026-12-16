import PPT.PencilBound
import PPT.Analytic.Pencil

/-!
The stronger projection budget for all nonzero square dimensions, and
the sharper coefficient contraction accounting. No additional axioms.
-/
namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [Hermitian K] {I : Type} {n : Nat}

/-- Optimizing the shift in the existing projection proof keeps the square
of the scalar trace, with no second spectral argument. -/
theorem ppt_pencil_trace_bonus (hn : 0 < n) (F : Frame I) (X : I → Matrix n K)
    (ppt : IsPPT (density F.opt.items (attach (eye n K) X))) :
    let r : K := ((n + (pairs n).length : Nat) : K)
    let t := total F.items (fun i => sq (tr (Frame.fin n) (X i)))
    Squares (total F.items (fun i => total F.items (fun j =>
        sq (tr (Frame.fin n) (mul (Frame.fin n) (X i) (X j))))) -
      ((((n:K)*(n:K)+t)^2/r) - (n:K)*(n:K)-2*t)) := by
  dsimp only
  let rNat := n+(pairs n).length
  let r : K := rNat
  have hr0 : 0 < rNat := by dsimp [rNat]; omega
  have hr : r ≠ 0 := by
    change (rNat:K) ≠ 0
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (n:=rNat) (by omega)
    rw [hk,Semiring.natCast_succ]
    exact natural_succ_ne_zero k
  let t := total F.items (fun i => sq (tr (Frame.fin n) (X i)))
  let u := (n:K)*(n:K)+t
  have ht : Squares t := Squares.sum _ _ fun i => Squares.norm _
  have hnK := Squares.natural (K:=K) n
  have hu : Squares u := (hnK.mul hnK).add ht
  have ha : Squares (u/r) := by
    rw [Field.div_eq_mul_inv]
    exact hu.mul ((Squares.natural rNat).inverse hr)
  obtain ⟨J,G,B,hB⟩ := ppt_factor _ _ ppt
  have e : mul (frame n) (mul G B (adj B)) (swapMat n K) =
      add (ident n K) (pencil F.items X) := by rw [hB,leading_swap]; rfl
  have bound := core_bound G B ha
  rw [core_square_trace,core_trace,e,sum_identity,tr_add,ident_trace] at bound
  rw [frame,pencil_trace,pencil_square] at bound
  have hcancel := Field.div_mul_cancel (x:=u) hr
  have hf : 2*(u/r)*u-(u/r)*(u/r)*r=u^2/r := by
    have H := congrArg (fun z => z*(u/r)) hcancel
    simp only [Field.div_eq_mul_inv]
    grind
  have hug : (n:K)*(n:K)+t=u := rfl
  change Squares ((n:K)*(n:K)+2*t+total F.items (fun i => total F.items (fun j =>
        sq (tr (Frame.fin n) (mul (Frame.fin n) (X i) (X j))))) -
        2*(u/r)*((n:K)*(n:K)+t)+(u/r)*(u/r)*r) at bound
  rw [hug] at bound
  change Squares (_ - (u^2/r-(n:K)*(n:K)-2*t))
  have hBetter : (n:K)*(n:K)+2*t+total F.items (fun i => total F.items (fun j =>
        sq (tr (Frame.fin n) (mul (Frame.fin n) (X i) (X j))))) -
        2*(u/r)*u+(u/r)*(u/r)*r =
       total F.items (fun i => total F.items (fun j =>
        sq (tr (Frame.fin n) (mul (Frame.fin n) (X i) (X j))))) -
        (u^2/r-(n:K)*(n:K)-2*t) := by grind
  rw [hBetter] at bound
  exact bound

#print axioms ppt_pencil_trace_bonus
end PPT.Inertia

namespace PPT.Five
open Std Lean.Grind Lean.Grind.OrderedRing
open PPT.Analytic (RowData total total_cons total_mono total_scale total_nn each_le_total energy)
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I : Type v}

theorem sharpen_rows (i : I) (L : List I) (w : I → R) (G : I → I → R)
    (hG : RowData (i::L) G) (hw : ∀ j ∈ i::L, 0 ≤ w j)
    (hcoeff : 0 ≤ 2*w i-PPT.Analytic.total L w) :
    energy (i::L) w G ≤ (w i)^2*G i i + (PPT.Analytic.total L w)^2 +
      (2*w i-PPT.Analytic.total L w)*PPT.Analytic.total L w*(1-G i i) := by
  have hi : i ∈ i::L := by simp
  have mem j (hj : j ∈ L) : j ∈ i::L := List.mem_cons_of_mem _ hj
  let β := PPT.Analytic.total L w
  let B := w i
  let P := PPT.Analytic.total L (fun j => w j*G i j)
  have hnn : 0 ≤ β := total_nn L fun j hj => hw j (mem j hj)
  have hB : 0 ≤ B := hw i hi
  have hx j (hj : j ∈ L) : w j ≤ β := each_le_total L (fun j hj => hw j (mem j hj)) hj
  have row_bound j (hj : j ∈ L) : PPT.Analytic.total L (G j) ≤ 1-G i j := by
    have h := hG.contract j (mem j hj)
    rw [total_cons,hG.symm j (mem j hj) i hi] at h
    grind
  have htail : energy L w G ≤ β*(β-P) := by
    unfold energy
    have eInner j (hj : j ∈ L) :
        PPT.Analytic.total L (fun k => w j*w k*G j k) ≤ β*(w j-w j*G i j) := by
      have hh := total_mono L (f := fun k => w j*w k*G j k)
        (g := fun k => (β*w j)*G j k) (by
        intro k hk
        have hprod := mul_le_mul_of_nonneg_right (hx k hk)
          (mul_nonneg (hw j (mem j hj)) (hG.nn j (mem j hj) k (mem k hk)))
        grind)
      rw [total_scale] at hh
      have hh' := mul_le_mul_of_nonneg_left (row_bound j hj)
        (mul_nonneg hnn (hw j (mem j hj)))
      grind
    have eOuter := total_mono L eInner
    rw [total_scale,PPT.Analytic.total_sub] at eOuter
    exact eOuter
  have hP : P ≤ β*(1-G i i) := by
    have hsum := hG.contract i hi
    rw [total_cons] at hsum
    have hmo := total_mono L (f := fun j => w j*G i j) (g := fun j => β*G i j)
      (by intro j hj; exact mul_le_mul_of_nonneg_right (hx j hj) (hG.nn i hi j (mem j hj)))
    rw [total_scale] at hmo
    have := mul_le_mul_of_nonneg_left (show PPT.Analytic.total L (G i) ≤ 1-G i i by grind) hnn
    grind
  have es : energy (i::L) w G = B^2*G i i+2*B*P+energy L w G := by
    have he : PPT.Analytic.total L (fun j => w j*w i*G j i) = PPT.Analytic.total L (fun j => w i*w j*G i j) := by
      have hh j (hj : j∈L) : w j*w i*G j i = w i*w j*G i j := by
        rw [hG.symm j (mem j hj) i hi]; grind
      apply le_antisymm
      · exact total_mono L (fun j hj => by rw [hh j hj]; grind)
      · exact total_mono L (fun j hj => by rw [hh j hj]; grind)
    unfold energy B P
    simp only [total_cons,PPT.Analytic.total_add]
    rw [he]
    have ht : PPT.Analytic.total L (fun j => w i*w j*G i j) = w i*PPT.Analytic.total L (fun j => w j*G i j) := by
      simp only [Semiring.mul_assoc,total_scale]
    rw [ht]
    grind
  have hHP := mul_le_mul_of_nonneg_left hP (show 0≤2*B-β from hcoeff)
  change _ ≤ B^2*G i i+β^2+(2*B-β)*β*(1-G i i)
  grind

#print axioms sharpen_rows
end PPT.Five


import PPT.Finite.PhaseClosure

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Mixed moments of averaged linear measurements

The averaging operation here is the same linear map carried by the
normalized pencil. The derivation uses only its algebraic laws.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace PPT.Bridge.Exchange
variable {K : Type} [Field K] [Hermitian K] {I Θ : Type} {n m : Nat}

theorem imag_real (L : Coordinates K R) (hc : Complete L) (x : K) (hx : bar x=x) :
    L.im x=0 := by
  obtain ⟨e,he⟩ := hc ⟨0,1⟩
  simp only [read,C.mk.injEq] at he
  have hh := L.real_mul _ e hx
  rw [re_product] at hh
  grind

theorem read_bar (L : Coordinates K R) (hc : Complete L) (x : K) :
    L.re (bar x)=L.re x ∧ L.im (bar x) = -L.im x := by
  have hi := imag_real L hc 1 Hermitian.bar_one
  have h := imag_real L hc (x+bar x)
      (by rw [Hermitian.bar_add,Hermitian.bar_bar]; grind)
  rw [L.im_add] at h
  have he : sq (x+1) = sq x+x+bar x+1 := by
    unfold sq
    rw [Hermitian.bar_add,Hermitian.bar_one]
    grind
  have hq := congrArg L.re he
  simp only [L.norm,L.add,L.im_add,L.toReadout.one] at hq
  grind

theorem read_pair (L : Coordinates K R) (hc : Complete L) (x y : K) :
    L.re (bar x*y) = pair false (read L x) (read L y) ∧
    L.im (bar x*y) = pair true (read L x) (read L y) := by
  obtain ⟨hr,hi⟩ := read_bar L hc x
  have he := read_product L hc (bar x) y
  simp only [read,times,C.mk.injEq] at he
  simp only [pair,read]
  grind

def cov (E : Average Θ K) (v : Θ → I → K) (ij : I × I) :=
  E.eval (fun θ => bar (v θ ij.1)*v θ ij.2)

theorem mixed_square (F : Frame I) (v y : I → K) :
    sq (PPT.total F.items (fun i => v i*y i)) =
    PPT.total (F.prod F).items (fun ij =>
      (bar (v ij.1)*v ij.2)*(bar (y ij.1)*y ij.2)) := by
  unfold sq
  rw [CommSemiring.mul_comm,PPT.total_bar,totals_product,total_prod]
  apply congrArg (PPT.total _)
  funext i
  apply congrArg (PPT.total _)
  funext j
  rw [Hermitian.bar_mul]
  grind

theorem average_expansion (E : Average Θ K) (F : Frame I)
    (v : Θ → I → K) (y : I → K) :
    E.eval (fun θ => sq (PPT.total F.items (fun i => v θ i*y i))) =
      PPT.total (F.prod F).items (fun ij => cov E v ij*(bar (y ij.1)*y ij.2)) := by
  simp only [mixed_square,Average.total_comm,Average.scale_right,cov]

def basisEntry (ij : Fin n × Fin n) : Matrix n K :=
  fun i j => (if ij.1=i then 1 else 0)*(if ij.2=j then 1 else 0)

def slots (n : Nat) := (Frame.fin n).prod (Frame.fin n)
def entries (A : Θ → Matrix n K) (θ : Θ) (ij : Fin n × Fin n) := A θ ij.1 ij.2

omit [Hermitian K] in
theorem center_entry (ij : Fin n × Fin n) (B : Matrix n K) :
    center (basisEntry ij) B = B ij.2 ij.1 := by
  change PPT.total (List.finRange n) (fun i => PPT.total (List.finRange n)
    (fun j => (if ij.1=i then 1 else 0)*(if ij.2=j then 1 else 0)*B j i)) = B ij.2 ij.1
  simp only [Semiring.mul_assoc,PPT.total_left,← sigma_total,sigma_delta]

omit [Hermitian K] in
theorem center_expansion (A : Θ → Matrix n K) (θ : Θ) (B : Matrix n K) :
    center (A θ) B = PPT.total (slots n).items (fun i => entries A θ i * center (basisEntry i) B) := by
  unfold slots
  rw [total_prod]
  simp only [center_entry]
  rfl

end Phase

end
end PPT.Finite

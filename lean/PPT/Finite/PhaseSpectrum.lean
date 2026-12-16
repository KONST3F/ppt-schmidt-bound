import PPT.Finite.PhaseFamily

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Spectral defect for a prescribed eigenvalue

Deflation starts with the eigenvalue being tested. This avoids
assuming that some previously chosen eigenvalue list contains it.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
variable {K : Type} [Field K] [Hermitian K] {n m : Nat}

def Disk (L : Coordinates K R) (A : Matrix n K) (τ : R) : Prop :=
  ∀ z, HasEigenvalue A z → L.re (sq z) ≤ τ

def loss (L : Coordinates K R) (A : Matrix n K) (τ : R) :=
  (n:R)*τ-L.re (traceSq A)

theorem square_bounds (L : Coordinates K R) (alg : EigenvalueExists K)
    {A : Matrix n K} {τ : R} (h : Disk L A τ) :
    -(n:R)*τ ≤ L.re (traceSq A) ∧ L.re (traceSq A) ≤ (n:R)*τ := by
  obtain ⟨z,hz,_,he⟩ := spectral_moments alg A
  have hh (i : Fin n) : -τ ≤ L.re (z i*z i) ∧ L.re (z i*z i) ≤ τ := by
    have hu := h _ (hz i)
    rw [L.norm] at hu
    have := sq_nonneg (a := L.re (z i))
    have := sq_nonneg (a := L.im (z i))
    rw [L.second]
    grind
  have hu := total_mono (List.finRange n) (f := fun i => L.re (z i*z i))
    (g := fun _ => τ) (fun i _ => (hh i).2)
  have hl := total_mono (List.finRange n) (f := fun _ => -τ)
    (g := fun i => L.re (z i*z i)) (fun i _ => (hh i).1)
  rw [PPT.Analytic.total_const,List.length_finRange] at hu hl
  unfold traceSq
  rw [he,sigma_total,L.toReadout.total_real]
  grind

omit [Hermitian K] in
theorem drop_eigenvalue {A : Matrix (n+1) K} {z : K} (hz : HasEigenvalue A z) :
    ∃ B : Matrix n K, (∀ u, HasEigenvalue B u → HasEigenvalue A u) ∧
      tr (Frame.fin (n+1)) A = z+tr (Frame.fin n) B ∧ traceSq A = z*z+traceSq B := by
  obtain ⟨U,V,hA⟩ := factor_shift hz
  subst A
  exact ⟨translated (mul (Frame.fin (n+1)) V U) z,
    fun _ h => lift_eigenvalue U V hz h,drop_moments U V z⟩

theorem single_defect (L : Coordinates K R) (alg : EigenvalueExists K)
    {A : Matrix n K} {τ : R} (h : Disk L A τ) {z : K} (hz : HasEigenvalue A z) :
    τ-(L.re z)^2+(L.im z)^2 ≤ loss L A τ := by
  cases n with
  | zero =>
    obtain ⟨_,⟨i,_⟩,_⟩ := hz
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨B,hB,_,he⟩ := drop_eigenvalue hz
    have := (square_bounds L alg (A := B) (τ := τ) (fun u hu => h _ (hB u hu))).2
    unfold loss
    rw [he,L.add,L.second,Semiring.natCast_succ]
    grind

variable [Roots R]

theorem odd_loss (L : Coordinates K R) (alg : EigenvalueExists K)
    {A : Matrix n K} {τ : R} (h : Disk L A τ) (ht : 0 ≤ τ) (hn : n%2=1) :
    τ-(L.re (tr (Frame.fin n) A))^2 ≤ loss L A τ := by
  obtain ⟨z,hz,htr,he⟩ := spectral_moments alg A
  have hh (i : Fin n) : (L.re (z i))^2 ≤ τ := by
    have hu := h _ (hz i)
    rw [L.norm] at hu
    have := sq_nonneg (a := L.im (z i))
    grind
  have hd := Geometry.odd_defect (L := List.finRange n) (x := fun i => L.re (z i))
    (y := fun i => L.im (z i)) ht (by simpa using hn) (fun i _ => hh i)
  have hq (i : Fin n) : τ-(L.re (z i))^2+(L.im (z i))^2 = τ-L.re (z i*z i) := by
    rw [L.second]; grind
  simp only [hq,PPT.Analytic.total_sub,PPT.Analytic.total_const,List.length_finRange] at hd
  unfold loss traceSq
  rw [he,htr,sigma_total,sigma_total,L.toReadout.total_real,L.toReadout.total_real]
  exact hd

theorem even_loss (L : Coordinates K R) (alg : EigenvalueExists K)
    {A : Matrix n K} {τ : R} (h : Disk L A τ) (ht : 0 ≤ τ) (hn : n%2=0)
    {z : K} (hz : HasEigenvalue A z) :
    2*τ-(L.re z)^2-(L.re (tr (Frame.fin n) A)-L.re z)^2 ≤ loss L A τ := by
  cases n with
  | zero =>
    obtain ⟨_,⟨i,_⟩,_⟩ := hz
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨B,hB,ht',he⟩ := drop_eigenvalue hz
    have hb := odd_loss L alg (A := B) (τ := τ) (fun u hu => h _ (hB u hu)) ht (by omega)
    have := sq_nonneg (a := L.im z)
    unfold loss at *
    rw [ht',he,L.add,L.add,L.second,Semiring.natCast_succ]
    grind

end Phase

end
end PPT.Finite

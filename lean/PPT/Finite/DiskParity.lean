import PPT.Finite.DiskCharts
import PPT.Analytic.Sums

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Odd parity on a real cube

The induction chooses the better endpoint in one coordinate at a time.
The shifted sum records the endpoints already chosen, via two counters.
No extreme-point existence theorem or compactness hypothesis is needed.
-/
namespace Geometry
open PPT.Analytic

variable {I : Type v} {L : List I} {x y : I → R} {s : R}

theorem endpoint_bound (s : R) (m n : Nat) (h : (m+n)%2 = 1) :
    s^2 ≤ (((m:R)-n)*s)^2 := by
  have hh : (1:R) ≤ ((m:R)-n)^2 := by
    rcases (show m+1 ≤ n ∨ n+1 ≤ m by omega) with hm|hn
    · have hp := natCast_le_natCast_of_le (R := R) _ _ hm
      rw [Semiring.natCast_add,Semiring.natCast_one] at hp
      have := le_sq (show (0:R) ≤ 1 by grind) (show (1:R) ≤ (n:R)-m by grind)
      grind
    · have hp := natCast_le_natCast_of_le (R := R) _ _ hn
      rw [Semiring.natCast_add,Semiring.natCast_one] at hp
      have := le_sq (show (0:R) ≤ 1 by grind) (show (1:R) ≤ (m:R)-n by grind)
      grind
  have := mul_le_mul_of_nonneg_right hh (sq_nonneg (a := s))
  grind

/-- Shifted parity estimate. It is often convenient to retain the
residual terms y² throughout the proof. -/
theorem signed_cube (hz : 0 ≤ s)
    (hx : ∀ i ∈ L, (x i)^2 ≤ s^2) (m n : Nat) (h : (m+n+L.length)%2 = 1) :
    s^2-(((m:R)-n)*s+total L x)^2 ≤ total L (fun i => s^2-(x i)^2+(y i)^2) := by
  induction L generalizing m n with
  | nil =>
    have := endpoint_bound s m n (by simpa using h)
    simp only [total_nil]
    grind
  | cons i L ih =>
    have hi := hx i (by simp)
    have hL : ∀ i ∈ L, (x i)^2 ≤ s^2 := fun j hj => hx j (List.mem_cons_of_mem _ hj)
    have hy := sq_nonneg (a := y i)
    rw [total_cons,total_cons]
    simp only [List.length_cons] at h
    by_cases hq : 0 ≤ ((m:R)-n)*s+total L x
    · have hp := ih hL m (n+1) (by omega)
      rw [Semiring.natCast_add,Semiring.natCast_one] at hp
      have hl := PPT.Finite.of_sq hz (show (-x i)^2 ≤ s^2 by grind)
      have := mul_nonneg hq (show 0 ≤ s+x i by grind)
      grind
    · have hp := ih hL (m+1) n (by omega)
      rw [Semiring.natCast_add,Semiring.natCast_one] at hp
      have hu := PPT.Finite.of_sq hz hi
      have := mul_nonneg (show 0 ≤ -(((m:R)-n)*s+total L x) by grind)
        (show 0 ≤ s-x i by grind)
      grind

variable [Roots R]
open Roots

theorem odd_defect {τ : R} (ht : 0 ≤ τ) (hn : L.length%2 = 1)
    (hx : ∀ i ∈ L, (x i)^2 ≤ τ) :
    τ-(total L x)^2 ≤ total L (fun i => τ-(x i)^2+(y i)^2) := by
  have hz : ∀ i ∈ L, (x i)^2 ≤ (root τ)^2 := by rw [sq _ ht]; exact hx
  have hh := signed_cube (y := y) (nn τ) hz 0 0 (by simpa using hn)
  rw [sq _ ht, Semiring.natCast_zero] at hh
  grind

theorem even_defect {τ : R} {i : I} (ht : 0 ≤ τ) (hn : L.length%2 = 1)
    (hx : ∀ i ∈ L, (x i)^2 ≤ τ) :
    2*τ-(x i)^2-(total (i::L) x-x i)^2 ≤
      total (i::L) (fun j => τ-(x j)^2+(y j)^2) := by
  have := odd_defect (y := y) ht hn hx
  have := sq_nonneg (a := y i)
  rw [total_cons,total_cons]
  grind

end Geometry

end
end PPT.Finite

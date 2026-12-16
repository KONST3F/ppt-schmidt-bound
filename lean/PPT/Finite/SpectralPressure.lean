import PPT.Finite.SpectralDomain
import PPT.Analytic.Pressure

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open PPT.Analytic

theorem normalized_count {D v : R} (hD : 0 < D) :
    (1+(v/D)^2)*D^2 = D*D+v*v ∧
    (1+(v/D)^2+2*(1/D))*D^2 = D*D+v*v+2*D := by
  have ht := Field.div_mul_cancel (x := v) (show D ≠ 0 by grind)
  have := congrArg (fun z => z^2) ht
  have := congrArg (fun z => z*D) (Field.div_mul_cancel (x := (1:R)) (show D ≠ 0 by grind))
  grind

theorem pressure_rescale {D v β Z g C M : R} (hD : 0 < D)
    (h : 100*(2-β)^2*(1+(v/D)^2)^2 ≤
      (1+(v/D)^2+2*(1/D))*(200*(1+(v/D)^2)+100*Z-100*g+200*β*C+739*β^2*M)) :
    pressure D v β + g - Z - tail β M ≤ 2*β*C := by
  let J := D*D+v*v
  let N := J+2*D
  let W := 1+(v/D)^2
  let B := W+2*(1/D)
  have hD2 : 0 < D^2 := sq_pos (by grind)
  have hN : 0 < N := by unfold N J; have := sq_nonneg (a := v); grind
  have hJ : W*D^2 = J := (normalized_count (v := v) hD).1
  have hn : B*D^2 = N := (normalized_count (v := v) hD).2
  have hp := mul_le_mul_of_nonneg_right h (mul_nonneg (show 0 ≤ D^2 by grind) (show 0 ≤ D^2 by grind))
  change 100*(2-β)^2*W^2*(D^2*D^2) ≤ B*(200*W+100*Z-100*g+200*β*C+739*β^2*M)*(D^2*D^2) at hp
  have hh : 100*(2-β)^2*J^2 ≤ N*(200*J + (100*Z-100*g+200*β*C+739*β^2*M)*D^2) := by
    rw [← hJ,← hn]
    grind
  have hsub : 4*(1-β/2)*(1-β/2)*J*J/N ≤
      2*J+(Z-g+2*β*C+tail β M)*D^2 := by
    rw [div_le hN]
    unfold tail
    grind
  have hleft : (4*(1-β/2)*(1-β/2)*J*J/N-2*J)/D^2 ≤
      Z-g+2*β*C+tail β M := by rw [div_le hD2]; grind
  change (4*(1-β/2)*(1-β/2)*J*J/N-2*J)/D^2 + g - Z - tail β M ≤ 2*β*C
  grind

theorem weight_inputs {D β : R} (hD : 6 ≤ D) (hb : β ≤ 1/5) :
    (weight D β+2)*(1+2*(1/D)) ≤ 2*(2-β)^2 ∧ 0 ≤ weight D β + 2 := by
  have hh := (weight_mono hD (show β ≤ β by grind) hb).1.nn
  have hl (a b : R) : smaller a b ≤ b := by unfold smaller; grind
  have hu : weight D β ≤ 8*(1-β/2)*(1-β/2)*D/(D+2)-2 := hl _ _
  have hx : weight D β+2 ≤ 8*(1-β/2)*(1-β/2)*D/(D+2) := by grind
  rw [le_div (by grind)] at hx
  have hd := (reciprocal hD).1
  have := congrArg (fun z => z*(weight D β+2)) hd
  refine ⟨?_,by grind⟩
  apply PPT.Analytic.cancel_pos (show 0 < D by grind)
  grind

variable [Roots R]
open Roots
variable {d v : Nat}

def majorantHead (D p β δ : R) :=
  rawHead D p δ (moment (1-δ) (root (1-δ))) * damping (weight D β) (harmonic (1-δ))

/-- The averaged spectral count and three energy estimates. The
mixed energy allowance is βC; the tail estimate uses M, not √M. -/
def SpectralPressure (d v : Nat) (β δ C : R) : Prop :=
  let D := (d:R)
  let ξ := 1/D
  let j := ((v:R)/D)^2
  let Z := majorantHead D (count d v) β δ
  let g := saving D β (root (1-δ))
  ∃ T H P U : R, j ≤ T ∧ 0 ≤ H ∧ Spectrum ξ β j T H P U ∧
    EnergyBounds β (root (moment (1-δ) (root (1-δ)))) T j H U Z C g (weight D β) 17

theorem spectral_room (s : Controls R d v) {C : R} (hd : 6 ≤ d)
    (hp : SpectralPressure d v s.β s.δ C) : room s ≤ 2*s.β*C := by
  obtain ⟨T,H,P,U,hj,hH,hS,hE⟩ := hp
  have hD := six (R := R) hd
  have hx := (reciprocal hD).2.1
  have h6 := (reciprocal hD).2.2.1
  have hb : s.β ≤ 1/5 := by
    refine le_trans s.beta.2 ?_
    rw [div_le (by grind)]; grind
  obtain ⟨hA,hA'⟩ := weight_inputs hD hb
  have hraw := sharpened_pressure (by grind) h6 s.beta.1 (by grind) sq_nonneg hj hH hA hA' hS hE
  have hδ := s.delta.2
  have hpos := pos_div (show (0:R) < 1 by grind) (show (0:R) < 3*d by grind)
  have ha : 0 < 1-s.δ := by grind
  have hh := nn (1-s.δ)
  have hs : 0 < root (1-s.δ) := by
    have := sq _ (show 0 ≤ 1-s.δ by grind)
    apply Classical.byContradiction
    intro hn
    have ht : root (1-s.δ) = 0 := by grind
    rw [ht] at this
    grind
  have hm : 0 ≤ moment (1-s.δ) (root (1-s.δ)) :=
    nn_div (by grind) (mul_pos (by grind) hs)
  rw [sq _ hm] at hraw
  exact pressure_rescale (show (0:R) < d by grind) hraw

end
end PPT.Finite

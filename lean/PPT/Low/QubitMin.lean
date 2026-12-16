import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
The compact part of determinant-one filtering: the actual minimizer
exists for every continuous cost bounded below by the product of the
two filter traces. No calculus or matrix square root occurs here.
-/

namespace PPT.Low
open Set

abbrev FilterParam := Fin 4 → ℝ

def filterTrace (p : FilterParam) : ℝ := p 0+p 1

def detOne (p : FilterParam) : Prop :=
  0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0*p 1-(p 2)^2-(p 3)^2=1

def unitParam : FilterParam := fun i => if i=0 ∨ i=1 then 1 else 0

theorem unit_det_one : detOne unitParam := by norm_num [detOne,unitParam]

theorem trace_ge_two {p : FilterParam} (h : detOne p) : 2 ≤ filterTrace p := by
  obtain ⟨ha,hb,hd⟩ := h
  have hp : 0 ≤ p 0+p 1 := add_nonneg ha hb
  have hp2 : 4 ≤ (p 0+p 1)^2 := by
    nlinarith [sq_nonneg (p 0-p 1),sq_nonneg (p 2),sq_nonneg (p 3)]
  by_contra! hsmall
  have hs : (p 0+p 1)^2 < (2:ℝ)^2 := by
    exact pow_lt_pow_left₀ (by simpa only [filterTrace] using hsmall) hp (by decide)
  norm_num at hs
  exact not_lt_of_ge hp2 hs

theorem coords_bounded_by_trace {p : FilterParam} (h : detOne p) (j : Fin 4) :
    |p j| ≤ filterTrace p := by
  obtain ⟨ha,hb,hd⟩ := h
  have hp : 0 ≤ filterTrace p := by exact add_nonneg ha hb
  have hidx : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hidx with rfl|rfl|rfl|rfl
  · rw [abs_of_nonneg ha,filterTrace]
    linarith
  · rw [abs_of_nonneg hb,filterTrace]
    linarith
  · apply abs_le_of_sq_le_sq _ hp
    unfold filterTrace
    nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 3)]
  · apply abs_le_of_sq_le_sq _ hp
    unfold filterTrace
    nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]

theorem detOne_closed : IsClosed {p : FilterParam | detOne p} := by
  have a : Continuous (fun p : FilterParam => p 0) := continuous_apply 0
  have b : Continuous (fun p : FilterParam => p 1) := continuous_apply 1
  have x : Continuous (fun p : FilterParam => p 2) := continuous_apply 2
  have y : Continuous (fun p : FilterParam => p 3) := continuous_apply 3
  exact (isClosed_le continuous_const a).inter
    ((isClosed_le continuous_const b).inter
      (isClosed_eq (((a.mul b).sub (x.pow 2)).sub (y.pow 2)) continuous_const))

theorem det_one_filter_minimizer (f : FilterParam × FilterParam → ℝ) (hf : Continuous f)
    (ε : ℝ) (hε : 0<ε)
    (lower : ∀ p : FilterParam × FilterParam, detOne p.1 → detOne p.2 →
      ε*filterTrace p.1*filterTrace p.2 ≤ f p) :
    ∃ p : FilterParam × FilterParam, detOne p.1 ∧ detOne p.2 ∧
      ∀ q : FilterParam × FilterParam, detOne q.1 → detOne q.2 → f p ≤ f q := by
  let e : FilterParam × FilterParam := (unitParam,unitParam)
  let c := f e
  let W := c/(2*ε)
  let s : Set (FilterParam × FilterParam) := {p | detOne p.1 ∧ detOne p.2 ∧ f p ≤ c}
  have closed : IsClosed s :=
    (detOne_closed.preimage continuous_fst).inter
      ((detOne_closed.preimage continuous_snd).inter (isClosed_le hf continuous_const))
  have ne_s : s.Nonempty := ⟨e,unit_det_one,unit_det_one,le_refl _⟩
  let lo : FilterParam × FilterParam := (fun _ => -W,fun _ => -W)
  let hi : FilterParam × FilterParam := (fun _ => W,fun _ => W)
  have incl : s ⊆ Icc lo hi := by
    rintro p ⟨hp,hq,hc⟩
    have H := (lower p hp hq).trans hc
    have pt := trace_ge_two hp
    have qt := trace_ge_two hq
    have Pu : filterTrace p.1 ≤ W := by
      apply (le_div_iff₀ (mul_pos (by norm_num) hε)).mpr
      have g := mul_le_mul_of_nonneg_left qt
        (mul_nonneg hε.le (show 0 ≤ filterTrace p.1 by linarith))
      linarith
    have Qu : filterTrace p.2 ≤ W := by
      apply (le_div_iff₀ (mul_pos (by norm_num) hε)).mpr
      have g := mul_le_mul_of_nonneg_left pt
        (mul_nonneg hε.le (show 0 ≤ filterTrace p.2 by linarith))
      linarith
    have HH (j : Fin 4) := abs_le.mp ((coords_bounded_by_trace hp j).trans Pu)
    have GG (j : Fin 4) := abs_le.mp ((coords_bounded_by_trace hq j).trans Qu)
    exact ⟨⟨fun j => (HH j).1, fun j => (GG j).1⟩,⟨fun j => (HH j).2,fun j => (GG j).2⟩⟩
  have comp : IsCompact s := isCompact_Icc.of_isClosed_subset closed incl
  obtain ⟨p,hp,hmin⟩ := comp.exists_isMinOn ne_s hf.continuousOn
  have H := hp
  rcases H with ⟨hp₁,hp₂,hpc⟩
  refine ⟨p,hp₁,hp₂,?_⟩
  intro q hq₁ hq₂
  by_cases hqc : f q ≤ c
  · exact hmin ⟨hq₁,hq₂,hqc⟩
  · exact hpc.trans (le_of_lt (lt_of_not_ge hqc))

end PPT.Low

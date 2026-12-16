import PPT.Finite.Monotone

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
attribute [local simp] ev_add ev_sub ev_mul ev_div ev_pow ev_nat ev_min ev_max
  ev0 ev1 ev2 ev3 ev4 ev5 ev7 ev8 ev10 ev11 ev14 ev16 ev32 ev73 ev87 ev100 ev204 ev368 ev739 ev1000

open Roots
variable [Roots R]

def harmonic (a : R) :=
  larger ((skew (root a))^2) (skew (root ((1+a)/2)))

def harmonicQ (b : Box) :=
  max ((skew (tQ b))^2) (skew (lo ((1+(1-b.q))/2)))

def count (d v : Nat) : Nat := (d+v)/2

def firstHead (D p δ : R) :=
  let l := 1-smaller δ (2/3)/2
  2*p*δ/(D*D*l*root l)

def firstHeadQ (d v : Nat) (b : Box) :=
  let l := 1-min b.q (2/3)/2
  2*(count d v:Rat)*b.q/((d:Rat)*d*l*lo l)

def vertex (δ M : R) :=
  larger (δ*δ*M) (2*δ/((1-δ/2)*root (1-δ/2)))

def vertexQ (b : Box) :=
  max (b.q*b.q*MQ b) (2*b.q/((1-b.q/2)*lo (1-b.q/2)))

def shoulder (p δ : R) := 368/100*(p-1)*(δ-2/3)

def rawHead (D p δ M : R) := by
  classical
  exact if 2/3 < δ then
    larger (firstHead D p δ) ((root (vertex δ M) + root (shoulder p δ))^2/D^2)
  else firstHead D p δ

def rawQ (d v : Nat) (b : Box) :=
  if 2/3 < b.q then
    max (firstHeadQ d v b)
      ((hi (vertexQ b) + hi (shoulder (count d v:Rat) b.q))^2/(d:Rat)^2)
  else firstHeadQ d v b

variable {d v : Nat} {b : Box} {s : Controls R d v}

theorem Local.harmonic (h : Local s b) :
    Bound (PPT.Finite.harmonic (1-s.δ)) (ev (harmonicQ b)) ∧ ev (harmonicQ b) ≤ (1:R) := by
  have hh := skew_bounds h.lowRoot.nn h.lowRoot.le h.root_le
  obtain ⟨_,_,hq,h1⟩ := h.delta
  have hr := h.outer.delta.2.1
  have hnn := s.delta.1
  have hlow := lo_bound (show 0 ≤ (1+(1-b.q))/2 by grind)
    (show ev ((1+(1-b.q))/2) ≤ (1+(1-s.δ))/2 by simp; grind)
  have hhigh : root ((1+(1-s.δ))/2) ≤ 1 := by
    apply of_sq (by grind)
    rw [sq _ (by grind)]
    grind
  have hh' := skew_bounds hlow.nn hlow.le hhigh
  have he := le_sq hh.1.hi hh.2
  have he' := hh'.2
  have hl (a a' : R) (ha : a^2 ≤ 1^2) (ha' : a' ≤ 1) : larger (a^2) a' ≤ 1 := by
    unfold larger; grind
  simp [PPT.Finite.harmonic,harmonicQ,skew]
  exact ⟨hh.1.sq.max hh'.1,hl _ _ he he'⟩

theorem Local.head1 (h : Local s b) :
    Bound (firstHead (d:R) (count d v) s.δ) (ev (firstHeadQ d v b)) := by
  have hD := six (R := R) h.dim
  have hp := natCast_nonneg (R := R) (a := count d v)
  have hu := h.parameter.min (same (show (0:R) ≤ 2/3 by grind))
  have hl (a : R) : smaller a (2/3) ≤ 2/3 := by unfold smaller; split <;> grind
  have hmin : (1:Rat)/4 ≤ 1-min b.q (2/3)/2 := by rw [Rat.min_def]; grind
  have hh := hu.le
  have hlr := lo_bound (show 0 ≤ 1-min b.q (2/3)/2 by grind)
    (show ev (1-min b.q (2/3)/2) ≤ 1-smaller s.δ (2/3)/2 by simp; grind)
  have hpos := ev_pos (R := R) (lo_positive hmin)
  have hc : Bound (1-smaller (ev b.q) ((2:R)/3)/2) (1-smaller s.δ (2/3)/2) :=
    ⟨by have := hl (ev b.q); grind,by grind⟩
  have hd := mul_pos (show (0:R) < d by grind) (show (0:R) < d by grind)
  have hden := ((same (show (0:R) ≤ d*d by grind)).mul hc).mul hlr
  have hden0 := mul_pos (mul_pos hd (show (0:R) < 1-smaller (ev b.q) (2/3)/2 by
    have := hl (ev b.q); grind)) hpos
  simp [firstHead,firstHeadQ]
  exact ((same (show (0:R) ≤ 2*count d v by grind)).mul h.parameter).div hden0 hden.le

theorem Local.vertex (h : Local s b) (ht : 0 < tQ b) :
    Bound (PPT.Finite.vertex s.δ (PPT.Finite.moment (1-s.δ) (root (1-s.δ)))) (ev (vertexQ b)) := by
  have hq := h.outer.delta.2.1
  have hv := h.parameter.le
  have hu := h.delta.2.2.2
  have hlr := lo_bound (show 0 ≤ 1-b.q/2 by grind)
    (show ev (1-b.q/2) ≤ 1-s.δ/2 by simp; grind)
  have hp := ev_pos (R := R) (lo_positive (show 1/4 ≤ 1-b.q/2 by grind))
  have hc : Bound (1-(ev b.q:R)/2) (1-s.δ/2) := ⟨by grind,by grind⟩
  have hd := mul_pos (show 0 < 1-(ev b.q:R)/2 by grind) hp
  simp [PPT.Finite.vertex,vertexQ]
  exact ((h.parameter.mul h.parameter).mul (h.moment ht)).max
    (((same (show (0:R) ≤ 2 by grind)).mul h.parameter).div hd (hc.mul hlr).le)

theorem Local.raw (h : Local s b) (ht : 0 < tQ b) :
    Bound (rawHead (d:R) (count d v) s.δ (PPT.Finite.moment (1-s.δ) (root (1-s.δ)))) (ev (rawQ d v b)) := by
  have hD := six (R := R) h.dim
  have hq := h.parameter.le
  have hbase := h.head1
  have hpc := h.dim
  have hp := natCast_le_natCast_of_le (R := R) 1 (count d v) (by unfold count; omega)
  unfold rawQ rawHead
  by_cases hq' : 2/3 < b.q
  · rw [ite_eq_left hq',ev_max]
    split
    next ht' =>
      have hw : Bound (shoulder (count d v:R) s.δ) (ev (shoulder (count d v:Rat) b.q)) := by
        simp [shoulder]
        exact (same (show (0:R) ≤ 368/100*((count d v:R)-1) by grind)).mul ⟨by grind,by grind⟩
      simp
      exact hbase.max (((hi_bound (h.vertex ht)).add (hi_bound hw)).sq.scale
        (sq_pos (show (d:R) ≠ 0 by grind)))
    next =>
      have hl (a b : R) : a ≤ larger a b := by unfold larger; grind
      exact hbase.relax (hl _ _)
  · have hh := ev_le (R := R) (show b.q ≤ 2/3 by grind)
    simp at hh
    rw [ite_eq_right hq',ite_eq_right (show ¬ 2/3 < s.δ by grind)]
    exact hbase

end
end PPT.Finite

import PPT.Analytic.Envelope
import PPT.Analytic.Error
import PPT.Analytic.Mode
import PPT.Analytic.Defect
import PPT.Analytic.Pencil
import PPT.Analytic.Pressure
import PPT.Analytic.Mixed

/-!
# Scalar cutoff for dimension at least 32

The theorem excludes the scalar data left by the analytic estimates. It is
not a formalization of the derivation of those estimates from a PPT matrix.
The carrier is an arbitrary linearly ordered commutative ring; roots are
recorded by nonnegative witnesses and polynomial identities.

Dictionary: `x=1/d`, `a=α`, `β=1-b`, `μ=|tr D|/d`, `r=|Im tr D|/d`,
`s=√α`, `m=√M_*`, `q=J₀/d²`, `Z=Z_*`.  The potentially positive saving
`g` only helps; the exclusion uses no property of it beyond `g ≥ 0`.
-/

namespace PPT.Analytic

open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A denominator-cleared lower bound of `1.63` on the pressure. -/
theorem pressure_lower {x β q : R} (h32 : 32*x ≤ 1) (h31 : 31*β ≤ 1)
    (hq : 1 ≤ q) : (q+2*x)*(200*q+163) < 100*(2-β)^2*q^2 := by
  have he := to_sq (show 0 ≤ (61:R) by grind) (show 61 ≤ 31*(2-β) by grind)
  have hq0 : 0 ≤ q := by grind
  have hqq := mul_le_mul_of_nonneg_right hq hq0
  have hβq := mul_le_mul_of_nonneg_right he (mul_nonneg hq0 hq0)
  have hxq := mul_le_mul_of_nonneg_right h32 hq0
  grind

/-- All the paper-specific scalar assumptions used by the cutoff. The
positive pressure denominator `q + 2*x` is cleared in `pressure`. -/
structure Obstruction (R : Type u) [CommRing R] [LE R] [LT R] (d : Nat) where
  x : R
  c : R
  β : R
  a : R
  μ : R
  r : R
  s : R
  m : R
  q : R
  g : R
  Z : R
  C : R
  reciprocal : (d : R)*x = 1
  positive : 0 < x
  ratio : c*(1+x) = 1-x
  weight : 0 ≤ β
  largest : c ≤ 1-β
  mass : c ≤ (1-β)^2 + β^2
  alpha_lower : 0 ≤ a
  alpha_upper : a ≤ 1
  trace_nonnegative : 0 ≤ μ
  trace_bound : 2*c*(1-β)*μ^2 ≤ surplus x c β a
  imaginary_nonnegative : 0 ≤ r
  imaginary_bound : 2*r^2 ≤ (1-a)*x
  root_nonnegative : 0 ≤ s
  root : s^2 = a
  moment_nonnegative : 0 ≤ m
  moment : 2*a*s*m^2 = 1+a
  leverage : 1 ≤ q
  saving : 0 ≤ g
  head : Head x a m Z ∨ ModeData x a Z
  mixed : Mixed x a s m μ r C
  pressure : 100*(2-β)^2*q^2 ≤ (q+2*x)*(200*q+100*Z-100*g+200*β*C+739*β^2*m^2)

/-- No scalar counterexample satisfying the analytic estimates exists
in any dimension `d ≥ 32`. -/
theorem large_dimension_exclusion {d : Nat} (hd : 32 ≤ d) (o : Obstruction R d) : False := by
  obtain ⟨x,c,β,a,μ,r,s,m,q,g,Z,C,hdx,hx,hc,hβ,hmax,hmass,ha,ha1,hμ,ht,hr,hi,
    hs,hs2,hm0,hm,hq,hg,hhead,hmix,hpress⟩ := o
  have h32 : 32*x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le 32 d hd) (show 0 ≤ x by grind)
    grind
  have h31 := weight_bound hx h32 hc hβ hmax hmass
  have hcr := (c_range hx h32 hc).1
  have hf : 0 ≤ surplus x c β a := by
    have := mul_nonneg (mul_nonneg (show 0 ≤ c by grind) (show 0 ≤ 1-β by grind))
      (mul_nonneg hμ hμ)
    grind
  have hα := alpha_bound hx h32 hc hβ h31 ha ha1 hf
  have ha12 : 12*x ≤ 25*a := by apply cancel_pos hx; grind
  have hβ8 : 7*β ≤ 8*a*x := by
    have := mul_pos hx hx
    grind
  have ha0 : 0 < a := by grind
  have hxs := root_ratio hx h32 ha12 hs hs2
  have hs0 : 0 < s := by grind
  have hmx := moment_bound hx h32 ha12 hs hs2 hm
  obtain ⟨hμ5,hr8⟩ := trace_bounds hx h32 hc hβ h31 ha ha1 hμ ht hi
  obtain ⟨hm1,hm2⟩ := weighted_moments hx hβ8 ha0 ha1 hs0 hs2 hxs hm0 hm
  have hC := mixed_bound hx h32 ha0 ha1 hs0 hm0 hm hμ hμ5 hr hr8 hmix
  have htail := tail_bound hx h32 hβ hm0 hm1 hm2 hC
  have hZ : 25*Z ≤ 13 := by
    rcases hhead with h | h
    · exact head_bound hx h32 ha ha1 hm0 hmx h
    · exact mode_head_bound hx h32 ha0 ha1 hs0 hs2 hm0 hm hmx h
  have hl := pressure_lower h32 h31 hq
  have := mul_le_mul_of_nonneg_left
    (show 200*q+100*Z-100*g+200*β*C+739*β^2*m^2 ≤ 200*q+163 by grind)
    (show 0 ≤ q+2*x by grind)
  grind

/-- A stronger entry point for the large-dimension cutoff. Instead of
postulating the pressure or trace inequalities, this takes spectral lists,
normalized traces, the unit-disk condition, row contraction and raw energy
estimates. The trace budget uses the intermediate mixed estimate before
replacing `|tr D|/d` by its (possibly larger) upper bound. -/
theorem large_spectral_exclusion {d : Nat} {I : Type v} {L : List I} {u v : I → R}
    {x c β a μ r s m Z C j T H P U : R} (hd : 32 ≤ d) (hdx : (d : R)*x = 1)
    (hx : 0 < x) (hμ : 0 ≤ μ) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hs2 : s^2 = a) (hm0 : 0 ≤ m) (hm : 2*a*s*m^2 = 1+a)
    (hp : PencilData d x c β a μ) (hD : DiskData x a r L u v)
    (hj : 0 ≤ j) (hT : j ≤ T) (hH : 0 ≤ H)
    (hS : Spectrum x β j T H P U) (hE : EnergyBounds β m T j H U Z C 0 0 0)
    (hhead : Head x a m Z ∨ ModeData x a Z) (hmix : Mixed x a s m μ r C) : False := by
  have h32 : 32*x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (natCast_le_natCast_of_le 32 d hd) (show 0 ≤ x by grind)
    grind
  obtain ⟨hc,hβ,hmax,hmass,ht⟩ := pencil_bounds hdx hx h32 hp
  obtain ⟨ha1,hi,_⟩ := disk_bounds hx hD
  have h31 := weight_bound hx h32 hc hβ hmax hmass
  have ha : 0 ≤ a := by rw [← hs2]; exact sq_nonneg
  have hpress := raw_pressure hβ (by grind) hj hT hH hx hS hE
  exact large_dimension_exclusion hd
    ⟨x,c,β,a,μ,r,s,m,1+T+H,0,Z,C,hdx,hx,hc,hβ,hmax,hmass,ha,ha1,hμ,ht,hr,hi,
      hs,hs2,hm0,hm,by grind,by grind,hhead,hmix,by grind⟩

end PPT.Analytic

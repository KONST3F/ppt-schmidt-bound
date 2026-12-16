import Std
import Init.Grind.Ordered.Field

/-! No calculus: ordered scalar identities for the d=5 disk primitive. -/
namespace PPT.D5.Primitive

open Lean.Grind Std
open Lean.Grind.OrderedRing
open Lean.Grind.Field.IsOrdered
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def A (x : R) : R := 2*x*(1-x)
def B (x : R) : R := 2*x*(1+x)
def N (x w : R) : R := w-A x
def D (x w : R) : R := w+B x

/-- Twice 256 times the cap gap is an exact chord plus a nonnegative remainder. -/
theorem low_cap {x L : R} (hL : 16*L=15) (hx : 1≤4*x) (hx' : 8*x≤7) :
    (L-A x)^2≤ A x*(A x+B x) := by
  have h₁ := mul_nonneg (show 0≤4*x-1 by grind) (show 0≤7-8*x by grind)
  have hsq := sq_nonneg (a := x)
  have h₂ := mul_nonneg h₁ (show 0≤64*x^2+72*x+63 by grind)
  have hp : (512:R)*(A x*(A x+B x)-(L-A x)^2) =
      156*x-9+(4*x-1)*(7-8*x)*(64*x^2+72*x+63) := by
    have := congrArg (fun t => t * (16*L+15)) hL
    have := congrArg (fun t => t * A x) hL
    unfold A B at *
    grind
  have hlo : (0:R)≤512*(A x*(A x+B x)-(L-A x)^2) := by grind
  have hs : (0:R)<512 := by grind
  have hz : (512:R)*0≤512*(A x*(A x+B x)-(L-A x)^2) := by grind
  have := (mul_le_mul_iff_of_pos_left hs).mp hz
  grind

/-- The nonnegative-Re(q) branch has w <= 2(1-x²). -/
theorem high_cap {x : R} (hx : 1≤2*x) (hx' : x≤1) :
    (2*(1-x^2)-A x)^2 ≤ A x*(A x+B x) := by
  have h := mul_nonneg (show 0≤2*x-1 by grind) (show 0≤x+1 by grind)
  have h' := mul_nonneg h (show 0≤1-x by grind)
  have he : A x*(A x+B x)-(2*(1-x^2)-A x)^2 =
      4*(1-x)*(2*x-1)*(x+1) := by
    unfold A B
    grind
  grind

theorem ratio_le {a b d1 d2 : R} (h1 : 0<d1) (h2 : 0<d2) (h : a*d2≤b*d1) :
    a*d1⁻¹ ≤ b*d2⁻¹ := by
  have i1 := Field.inv_mul_cancel (show d1≠0 by grind)
  have i2 := Field.inv_mul_cancel (show d2≠0 by grind)
  have hm := mul_nonneg (show 0≤d1⁻¹ by exact inv_nonneg_iff.mpr (by grind))
    (show 0≤d2⁻¹ by exact inv_nonneg_iff.mpr (by grind))
  have hs := mul_le_mul_of_nonneg_right h hm
  grind

/-- Three times the prefactor before sqrt; expressed as sum of two ratios. -/
def pref3 (x w : R) : R :=
  (N x w * w⁻¹)*(1+x)⁻¹ + N x w*(w*D x w)⁻¹

/-- Exact rational-difference proof, no differentiation. -/
theorem pref_mono {x w y L : R} (hx : 0<x) (hx' : x≤1)
    (hw : 0<w) (hA : A x≤w) (hwy : w≤y) (hy : y≤L)
    (hc : (L-A x)^2≤A x*(A x+B x)) :
    pref3 x w ≤ pref3 x y := by
  have hAnn := mul_nonneg (show 0≤2*x by grind) (show 0≤1-x by grind)
  have hBnn := mul_nonneg (show 0≤2*x by grind) (show 0≤1+x by grind)
  change 0≤A x at hAnn
  change 0≤B x at hBnn
  have hwD : 0<D x w := by unfold D; grind
  have hyD : 0<D x y := by unfold D; grind
  have hy0 : 0<y := by grind
  have h₁ := mul_le_mul_of_nonneg_right (show w-A x≤L-A x by grind)
    (show 0≤y-A x by grind)
  have h₂ := mul_le_mul_of_nonneg_left (show y-A x≤L-A x by grind)
    (show 0≤L-A x by grind)
  have hcap : (w-A x)*(y-A x)≤A x*(A x+B x) := by grind
  have h₃ := mul_nonneg (show 0≤y-w by grind)
    (show 0≤A x*(w+y+B x)-w*y by grind)
  have h₄ := mul_nonneg hAnn (show 0≤y-w by grind)
  have hxy : N x w * y≤ N x y * w := by unfold N; grind
  have hxy' : N x w*(y*D x y)≤ N x y*(w*D x w) := by
    unfold N D
    grind
  have h5 := ratio_le hw hy0 hxy
  have h6 := ratio_le (mul_pos hw hwD) (mul_pos hy0 hyD) hxy'
  have h7 := mul_le_mul_of_nonneg_right h5
    (inv_nonneg_iff.mpr (show 0≤1+x by grind))
  unfold pref3
  grind

theorem bulk_endpoint {x : R} (hx : 0<x) (hx' : x<1) :
    2*(1+x)^2 * pref3 x (2*(1-x^2)) = 3 := by
  let L := 2*(1-x^2)
  have hL : 0<L := by
    have := mul_pos (show 0<1-x by grind) (show 0<1+x by grind)
    unfold L
    grind
  have hD : D x L = 2*(1+x) := by unfold L D B; grind
  have hN : N x L*(1+x)=L := by unfold L N A; grind
  have hLinv := Field.mul_inv_cancel (show L≠0 by grind)
  have hib := Field.mul_inv_cancel (show (1+x)≠0 by grind)
  have hprod := Field.mul_inv_cancel (show L*D x L≠0 by
    have := mul_pos hL (show 0<D x L by grind); grind)
  change 2*(1+x)^2 * pref3 x L = 3
  unfold pref3
  have h1 := congrArg (fun z => z*L⁻¹) hN
  have h2 := congrArg (fun z => z*(L*D x L)⁻¹) hN
  grind

/-- The negative-Re(q) branch has l≥2 Im(λ)^2, and its prefactor
is bounded after multiplying by 1+x. Here y2 is Im(λ)^2. -/
theorem negative_regime {x y2 l : R} (hx : x≤1) (hy : 1-x^2≤y2) (hl : 2*y2≤l) :
    (1+x)*((1-x)^2+y2)≤l := by
  have := mul_le_mul_of_nonneg_left hy (show 0≤1-x by grind)
  grind

/-- On x ≥ s0, the radicand 4L/x−1/2+8x is bounded by 4L+15/2.
State the part without 1/2 after multiplication by x. -/
theorem radicand_bulk {x L : R} (hx : 1≤2*x) (hx' : x≤1) (hL : L≤1) :
    4*L+8*x*x≤(4*L+8)*x := by
  have := mul_nonneg (show 0≤1-x by grind) (show 0≤2*x-L by grind)
  grind

/-- Very large real part: Q≤l/8+u²/16, J sqrt(rad)≤7/2.
This is the integer-cleared estimate W≤7 l/16+u²/4. -/
theorem large_real_bound {Q l u J : R} (hq : 0≤Q)
    (hQ : 16*Q≤2*l+u^2) (hJ : 2*J≤7) : 16*Q*J≤7*l+4*u^2 := by
  have h0 := mul_le_mul_of_nonneg_left hJ hq
  have h1 := mul_le_mul_of_nonneg_right hQ (show (0:R)≤7 by grind)
  have h2 := sq_nonneg (a := u)
  grind

/-- Endpoint maxima for N(l,x)=l−2x+2x² without a convexity library. -/
theorem numerator_endpoints {l x a b : R} (ha : a≤x) (hb : x≤b) :
    l-2*x+2*x*x≤l-2*a+2*a*a ∨ l-2*x+2*x*x≤l-2*b+2*b*b := by
  by_cases h : 2*x≤1
  · have := mul_nonneg (show 0≤x-a by grind) (show 0≤1-x-a by grind)
    left
    grind
  · have := mul_nonneg (show 0≤b-x by grind) (show 0≤x+b-1 by grind)
    right
    grind

def rad (l x : R) := 4*l*x⁻¹+8*x

/-- Endpoint maxima for 4 l/x + 8x; the omitted −1/2 is constant. -/
theorem rad_endpoints {l x a b : R} (ha0 : 0<a) (ha : a≤x) (hb : x≤b) :
    rad l x≤rad l a ∨ rad l x≤rad l b := by
  have hx0 : 0<x := by grind
  have hb0 : 0<b := by grind
  have ia := Field.inv_mul_cancel (show a≠0 by grind)
  have ix := Field.inv_mul_cancel (show x≠0 by grind)
  have ib := Field.inv_mul_cancel (show b≠0 by grind)
  by_cases h : 2*x*a≤l
  · have hm := mul_nonneg (show 0≤x-a by grind) (show 0≤l-2*x*a by grind)
    have hpos := mul_pos hx0 ha0
    have e : rad l a*(x*a)-rad l x*(x*a)=4*((x-a)*(l-2*x*a)) := by
      unfold rad
      grind
    have := mul_nonneg (show (0:R)≤4 by grind) hm
    left
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    grind
  · have hp := mul_le_mul_of_nonneg_left (show a≤b by grind) (show 0≤2*x by grind)
    have hm := mul_nonneg (show 0≤b-x by grind) (show 0≤2*x*b-l by grind)
    have hpos := mul_pos hx0 hb0
    have e : rad l b*(x*b)-rad l x*(x*b)=4*((b-x)*(2*x*b-l)) := by
      unfold rad
      grind
    have := mul_nonneg (show (0:R)≤4 by grind) hm
    right
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    grind

#print axioms PPT.D5.Primitive.low_cap
#print axioms PPT.D5.Primitive.pref_mono
#print axioms PPT.D5.Primitive.bulk_endpoint
#print axioms PPT.D5.Primitive.rad_endpoints

theorem root_le {r t : R} (ht : 0≤t) (hs : r^2≤t^2) : r≤t := by
  by_cases h : r≤t
  · exact h
  · have ha : 0<r-t := by grind
    have hb : 0<r+t := by grind
    have := mul_pos ha hb
    grind

/-- Move a true spectral square-root multiplier to a larger total-defect
argument wBound. Equalities are doubled to avoid 1/2. -/
theorem root_at_defect_bound {x w wBound r rBound : R} (hx : 0<x) (hw : w≤wBound)
    (ht : 0≤rBound) (hr : 2*r^2+1=2*rad w x)
    (hup : 2*rad wBound x≤2*rBound^2+1) : r≤rBound := by
  have hm := mul_le_mul_of_nonneg_right hw (inv_nonneg_iff.mpr (by grind : 0≤x))
  unfold rad at *
  apply root_le ht
  grind

/-- Bulk multiplier bound from s0 ≤ x ≤ 1 and L0 ≤ 1. -/
theorem bulk_root {x w L r RB : R} (hx : 1≤2*x) (hx' : x≤1) (hL : L≤1)
    (hw : w≤L) (hr : 2*r^2+1=2*rad w x) (hR : 0≤RB)
    (hRsq : 8*L+15≤2*RB^2) : r≤RB := by
  have hx0 : 0<x := by grind
  have i := Field.inv_mul_cancel (show x≠0 by grind)
  have he : rad L x*x=4*L+8*x*x := by unfold rad; grind
  have bound : rad L x≤4*L+8 := by
    apply (mul_le_mul_iff_of_pos_right hx0).mp
    rw [he]
    exact radicand_bulk hx hx' hL
  apply root_at_defect_bound hx0 hw hR hr
  grind

/-- Low real-part region: use a uniform rational upper L0 on the defect
and the 15/16 scalar cap, then take the prefactor at L0. -/
theorem low_region {x w L ell r R0 W : R}
    (hx : 1≤4*x) (hx' : 8*x≤7) (hL : 16*L≤15)
    (hw : 0<w) (hA : A x≤w) (hwl : w≤L) (hle : w≤ell)
    (hr : 0≤r) (hR0 : 0≤R0) (hrs : r≤R0)
    (hprimitive : 3*W≤w*pref3 x w*r) :
    3*W≤ell*pref3 x L*R0 := by
  let cap := (15:R)*(16:R)⁻¹
  have hcap : 16*cap=15 := by
    have := Field.inv_mul_cancel (show (16:R)≠0 by grind)
    unfold cap
    grind
  have hc : L≤cap := by
    apply (mul_le_mul_iff_of_pos_left (show (0:R)<16 by grind)).mp
    grind
  have hx0 : 0<x := by grind
  have hp := pref_mono hx0 (show x≤1 by grind) hw hA hwl hc (low_cap hcap hx hx')
  have h0 : 0≤pref3 x w := by
    have hn : 0≤N x w := by unfold N; grind
    have hd : 0≤D x w := by
      have := mul_nonneg (show 0≤2*x by grind) (show 0≤1+x by grind)
      unfold D B
      grind
    have ha := inv_nonneg_iff.mpr (show 0≤w by grind)
    have hb := inv_nonneg_iff.mpr (show 0≤1+x by grind)
    have hh := inv_nonneg_iff.mpr (mul_nonneg (show 0≤w by grind) hd)
    unfold pref3
    have := mul_nonneg (mul_nonneg hn ha) hb
    have := mul_nonneg hn hh
    grind
  have hpr : 0≤pref3 x L := by grind
  have := mul_le_mul_of_nonneg_right hp hr
  have := mul_le_mul_of_nonneg_left hrs hpr
  have h4 : pref3 x w*r≤pref3 x L*R0 := by grind
  have := mul_le_mul_of_nonneg_left h4 (show 0≤w by grind)
  have := mul_le_mul_of_nonneg_right hle (mul_nonneg hpr hR0)
  grind

/-- Combine an x-interval's two endpoint numerator bounds and the left
endpoint reciprocal bound into a single prefactor upper bound. -/
theorem pref_interval {a b x L m : R} (ha0 : 0<a) (hL : 0<L)
    (ha : a≤x) (hb : x≤b) (hn : 0≤N x L)
    (hmA : N a L≤m) (hmB : N b L≤m) :
    pref3 x L≤(m*L⁻¹)*((1+a)⁻¹+(D a L)⁻¹) := by
  have eN (y : R) : N y L=L-2*y+2*y*y := by unfold N A; grind
  have hn' := numerator_endpoints (l := L) ha hb
  have hnBound : N x L≤m := by
    rw [eN a] at hmA
    rw [eN b] at hmB
    rw [eN x]
    rcases hn' with h|h <;> grind
  have hda : 0<D a L := by
    have := mul_pos (show 0<2*a by grind) (show 0<1+a by grind)
    unfold D B
    grind
  have hB := mul_nonneg (show 0≤x-a by grind) (show 0≤2+2*x+2*a by grind)
  have hdx : D a L≤D x L := by unfold D B; grind
  have hdxp : 0<D x L := by grind
  have hi := ratio_le (show 0<1+x by grind) (show 0<1+a by grind)
    (show (1:R)*(1+a)≤1*(1+x) by grind)
  have hj := ratio_le hdxp hda (show (1:R)*D a L≤1*D x L by grind)
  have hrec : (1+x)⁻¹+(D x L)⁻¹≤(1+a)⁻¹+(D a L)⁻¹ := by
    simp only [Semiring.one_mul] at hi hj
    grind
  have hrec0 : 0≤(1+a)⁻¹+(D a L)⁻¹ := by
    have := inv_nonneg_iff.mpr (show 0≤1+a by grind)
    have := inv_nonneg_iff.mpr (show 0≤D a L by grind)
    grind
  have hl0 := inv_nonneg_iff.mpr (show 0≤L by grind)
  have h1 := mul_le_mul_of_nonneg_left hrec (mul_nonneg hn hl0)
  have hm := mul_le_mul_of_nonneg_right hnBound hl0
  have h2 := mul_le_mul_of_nonneg_right hm hrec0
  unfold pref3
  rw [Field.inv_mul]
  grind

/-- Convert the local bulk bound 2(1+x)^2 W ≤ ell*r into the
common bulk constant using the lower endpoint s0 and root envelope RB. -/
theorem bulk_widen {s x ell r RB W : R} (hs : 0≤s) (hx : s≤x)
    (hW : 0≤W) (he : 0≤ell) (hR : r≤RB)
    (hprim : 2*(1+x)^2*W≤ell*r) : 2*(1+s)^2*W≤ell*RB := by
  have h0 := mul_nonneg (show 0≤x-s by grind) (show 0≤2+x+s by grind)
  have h1 := mul_le_mul_of_nonneg_right (show 2*(1+s)^2≤2*(1+x)^2 by grind) hW
  have h2 := mul_le_mul_of_nonneg_left hR he
  grind

theorem bulk_positive_region {x w ell L r s RB W : R}
    (hs : 1≤2*s) (hsx : s≤x) (hx : x<1) (hL : L≤1) (hwL : w≤L)
    (hw : 0<w) (hA : A x≤w) (hw2 : w≤2*(1-x^2)) (hwe : w≤ell)
    (hr : 0≤r) (hrs : 2*r^2+1=2*rad w x) (hRB : 0≤RB)
    (hRBs : 8*L+15≤2*RB^2) (hW : 0≤W) (hp : 3*W≤w*pref3 x w*r) :
    2*(1+s)^2*W≤ell*RB := by
  have hx2 : 1≤2*x := by grind
  have hR := bulk_root hx2 (show x≤1 by grind) hL hwL hrs hRB hRBs
  have hx0 : 0<x := by grind
  have hpref := pref_mono hx0 (show x≤1 by grind) hw hA hw2
    (show 2*(1-x^2)≤2*(1-x^2) by grind) (high_cap hx2 (by grind))
  have hsquare := sq_nonneg (a := 1+x)
  have h1 := mul_le_mul_of_nonneg_right hpref (show 0≤2*(1+x)^2 by grind)
  have h2 := bulk_endpoint hx0 hx
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (show 0≤w by grind) hr)
  have e : pref3 x (2*(1-x^2))*(2*(1+x)^2)=3 := by grind
  rw [e] at h3
  have h4 := mul_le_mul_of_nonneg_right hp (show 0≤2*(1+x)^2 by grind)
  have h5 := mul_le_mul_of_nonneg_right hwe hr
  have h6 : 3*(2*(1+x)^2*W) ≤ 3*(ell*r) := by grind
  apply bulk_widen (show 0≤s by grind) hsx hW (show 0≤ell by grind) hR
  exact (mul_le_mul_iff_of_pos_left (show (0:R)<3 by grind)).mp h6

theorem bulk_negative_region {x y2 w ell L r s RB W : R}
    (hs : 1≤2*s) (hsx : s≤x) (hx : x≤1) (hL : L≤1) (hwL : w≤L)
    (hy : 1-x^2≤y2) (he : 2*y2≤ell) (hr : 0≤r) (hrs : 2*r^2+1=2*rad w x)
    (hRB : 0≤RB) (hRBs : 8*L+15≤2*RB^2) (hW : 0≤W)
    (hp : 2*(1+x)*W≤((1-x)^2+y2)*r) :
    2*(1+s)^2*W≤ell*RB := by
  have hR := bulk_root (show 1≤2*x by grind) hx hL hwL hrs hRB hRBs
  have h1 := negative_regime hx hy he
  have h2 := mul_le_mul_of_nonneg_right hp (show 0≤1+x by grind)
  have h3 := mul_le_mul_of_nonneg_right h1 hr
  have hx1 := mul_nonneg (show 0≤1-x by grind) (show 0≤1+x by grind)
  apply bulk_widen (show 0≤s by grind) hsx hW (show 0≤ell by grind) hR
  grind

theorem large_mult_bound {r J : R} (hrs : 2*r^2≤19) (h : 8*J≤9*r) : 2*J≤7 := by
  have hb := root_le (show (0:R)≤28 by grind) (show (9*r)^2≤28^2 by grind)
  grind

#print axioms PPT.D5.Primitive.low_region
#print axioms PPT.D5.Primitive.pref_interval
#print axioms PPT.D5.Primitive.bulk_positive_region
#print axioms PPT.D5.Primitive.bulk_negative_region

def geometricD (x y2 : R) : R := 1+x^2+y2+2*x
def geometricN (x y2 : R) : R := 1+x^2+y2-2*x

/-- Converts the exact Cayley ratio radicand into the form used by scalar
region estimates. The spectral calculation supplies the three equations
from eigenvalue real part, imaginary part squared, and Cayley parameter. -/
theorem geometric_rad {x y2 q r w : R} (hx : 0<x) (hw : w=1-x^2+y2)
    (hq : q*geometricD x y2=geometricN x y2)
    (hrs : 2*(1-q)*r^2=15+17*q) :
    2*r^2+1=2*rad w x := by
  have e := congrArg (fun z => z*geometricD x y2) hrs
  have he := congrArg (fun z => z*(2*r^2+17)) hq
  have hxx := Field.mul_inv_cancel (show x≠0 by grind)
  have heq : x*(2*r^2+1)=(2*rad w x)*x := by
    unfold geometricD geometricN rad at *
    grind
  have := congrArg (fun z => z*x⁻¹) heq
  grind

/-- Equality relating the exact chord bound to the prefactor of the
nonnegative-real-Cayley regime. No primitive integral bounds are assumed
except the supplied raw envelope W ≤ q J r. -/
theorem positive_input {x y2 q rq r w J W : R}
    (hx : 0<x) (hy : 0≤y2) (hw : w=1-x^2+y2) (hw0 : 0<w)
    (hq : q*geometricD x y2=geometricN x y2)
    (hrq : rq * geometricD x y2 = 1-x^2-y2)
    (hJ : 3*(1+rq)*J=3+rq) (hp : W≤q*J*r) :
    3*W≤w*pref3 x w*r := by
  have hD : D x w=geometricD x y2 := by unfold D B geometricD; grind
  have hN : N x w=geometricN x y2 := by unfold N A geometricN; grind
  have hD0 : 0<D x w := by
    have := sq_nonneg (a := x)
    unfold geometricD at hD
    grind
  have hwa := Field.mul_inv_cancel (show w≠0 by grind)
  have hxb := Field.mul_inv_cancel (show 1+x≠0 by grind)
  have hd := Field.mul_inv_cancel (show D x w≠0 by grind)
  have e := congrArg (fun v => v*geometricD x y2) hJ
  have e' := congrArg (fun v => v*(3*J-1)) hrq
  have jEq : 3*J*(1+x)=1+x+geometricD x y2 := by
    unfold geometricD at *
    grind
  have j2 := congrArg (fun v => v*(1+x)⁻¹*q) jEq
  have qa := congrArg (fun v => v*(D x w)⁻¹) hq
  rw [← hD,← hN] at qa
  have qb := congrArg (fun v => v*(1+x)⁻¹) hq
  rw [← hD,← hN] at qb
  have eqPref : 3*q*J=w*pref3 x w := by
    unfold pref3
    rw [Field.inv_mul]
    grind
  calc
    3*W ≤ 3*(q*J*r) := mul_le_mul_of_nonneg_left hp (by grind)
    _ = (3*q*J)*r := by simp only [Semiring.mul_assoc]
    _ = w*pref3 x w*r := by rw [eqPref]

theorem negative_input {x y2 q rq r J W : R}
    (hx : 0<x) (hq : q*geometricD x y2=geometricN x y2)
    (hrq : rq * geometricD x y2 = 1-x^2-y2)
    (hJ : (1+rq)*J=1) (hp : W≤q*J*r) :
    2*(1+x)*W≤((1-x)^2+y2)*r := by
  have e := congrArg (fun v => v*geometricD x y2) hJ
  have e' := congrArg (fun v => v*J) hrq
  have ee : 2*(1+x)*J=geometricD x y2 := by
    unfold geometricD at *
    grind
  have eqa := congrArg (fun v => v*q*r) ee
  have eqb := congrArg (fun v => v*r) hq
  have hpp := mul_le_mul_of_nonneg_left hp (show 0≤2*(1+x) by grind)
  unfold geometricN at *
  grind

/-- X ≥ 1 branch with the full pencil geometric input. Here u=|ζ|²,
ell=1+u−x²+y2, and q,rq are |Cayley|² and Re(Cayley). -/
theorem large_geometry {x y2 u ell q rq r J W : R}
    (hx : 1≤x) (hy : 0≤y2) (hu : 2*u≤1) (hunit : x^2+y2≤1+u)
    (hell : ell=1+u-x^2+y2) (hq0 : 0≤q)
    (hq : q*geometricD x y2=geometricN x y2)
    (hrq : rq * geometricD x y2 = 1-x^2-y2)
    (hr : 0≤r) (hrs : 2*(1-q)*r^2=15+17*q)
    (hj : 0≤J)
    (hJp : 0≤rq → 3*(1+rq)*J=3+rq)
    (hJn : rq<0 → (1+rq)*J=1) (hp : W≤q*J*r) :
    16*W≤7*ell+4*u^2 := by
  have hs := mul_nonneg (show 0≤x-1 by grind) (show 0≤x+1 by grind)
  have hD4 : 4≤geometricD x y2 := by unfold geometricD; grind
  have hd : 0<geometricD x y2 := by grind
  have hQ9 : 9*q≤1 := by
    apply (mul_le_mul_iff_of_pos_right hd).mp
    unfold geometricD geometricN at *
    grind
  have hRq9 : -1≤9*rq := by
    apply (mul_le_mul_iff_of_pos_right hd).mp
    unfold geometricD at *
    grind
  have hJ8 : 8*J≤9 := by
    by_cases h : 0≤rq
    · have hpol : rq≤0 := by
        apply (mul_le_mul_iff_of_pos_right hd).mp
        grind
      have hh := hJp h
      grind
    · have hh := hJn (by grind)
      have := mul_le_mul_of_nonneg_right (show (8:R)≤9*(1+rq) by grind) hj
      have := congrArg (fun v => 9*v) hh
      grind
  have hr2 := sq_nonneg (a := r)
  have hrr : 2*r^2≤19 := by
    have := mul_le_mul_of_nonneg_right (show (8:R)≤9*(1-q) by grind) hr2
    have := congrArg (fun v => 9*v) hrs
    grind
  have hJr8 : 8*(J*r)≤9*r := by
    have := mul_le_mul_of_nonneg_right hJ8 hr
    grind
  have hJr := large_mult_bound hrr hJr8
  have hsum : 2*(x-1)≤u := by
    have := mul_nonneg (show 0≤x-1 by grind) (show 0≤x-1 by grind)
    grind
  have hsq : 4*(x-1)^2≤u^2 := by
    have := mul_nonneg (show 0≤u-2*(x-1) by grind) (show 0≤u+2*(x-1) by grind)
    grind
  have hqL : 16*q≤2*ell+u^2 := by
    have hb := mul_le_mul_of_nonneg_left hD4 hq0
    unfold geometricN at hq
    grind
  have hlarge := large_real_bound hq0 hqL hJr
  grind

#print axioms PPT.D5.Primitive.geometric_rad
#print axioms PPT.D5.Primitive.positive_input
#print axioms PPT.D5.Primitive.negative_input
#print axioms PPT.D5.Primitive.large_geometry

/-- Fully scalar passage from the Cayley primitive envelope to the
certificate's piecewise bound. The two outward numerical envelopes have
exactly their meaning in the finite procedure: one common bulk root, or
an appropriate low-X bin whose checked coefficient bounds B0. This theorem
does not construct spectral traces or prove the primitive norm envelope. -/
theorem primitive_certificate {a s L x y2 u ell q rq r J W B0 : R}
    (ha : 1≤4*a) (ha' : 10*a≤7) (hax : a≤x)
    (hL : L=1-a^2) (hs : 0≤s) (hsr : 2*s^2=2-L)
    (hy : 0≤y2) (hu : 0≤u) (hu1 : 2*u≤1) (hunit : x^2+y2≤1+u)
    (hell : ell=1+u-x^2+y2) (heL : ell≤L) (hq0 : 0≤q)
    (hq : q*geometricD x y2=geometricN x y2)
    (hrq : rq * geometricD x y2 = 1-x^2-y2)
    (hr : 0≤r) (hrs : 2*(1-q)*r^2=15+17*q)
    (hj : 0≤J) (hW : 0≤W)
    (hJp : 0≤rq → 3*(1+rq)*J=3+rq)
    (hJn : rq<0 → (1+rq)*J=1)
    (hp : W≤q*J*r) (hB0 : 7≤16*B0)
    (bulk : ∃ RB : R, 0≤RB ∧ 8*L+15≤2*RB^2 ∧ RB≤2*(1+s)^2*B0)
    (low : x≤s → ∃ RL : R, 0≤RL ∧ 2*rad L x≤2*RL^2+1 ∧ pref3 x L*RL≤3*B0) :
    16*W≤16*ell*B0+4*u^2 := by
  have he0 : 0≤ell := by grind
  have huu := sq_nonneg (a := u)
  by_cases hx1 : 1≤x
  · have hb := large_geometry hx1 hy hu1 hunit hell hq0 hq hrq hr hrs hj hJp hJn hp
    have := mul_le_mul_of_nonneg_left hB0 he0
    grind
  · have hx : x<1 := by grind
    have hx0 : 0<x := by grind
    let w := 1-x^2+y2
    have hw : w=1-x^2+y2 := rfl
    have hwe : w≤ell := by grind
    have hwL : w≤L := by grind
    have hlmax : L≤1 := by
      have := sq_nonneg (a := a)
      grind
    have haa := mul_nonneg (show 0≤4*a-1 by grind) (show 0≤4*a+1 by grind)
    have hab := mul_nonneg (show 0≤7-10*a by grind) (show 0≤7+10*a by grind)
    have hlcap : 16*L≤15 := by grind
    have hs0 : 1≤2*s := by
      have e := root_le (show 0≤2*s by grind) (show (1:R)^2≤(2*s)^2 by grind)
      grind
    have hs1 : 8*s≤7 := by
      apply root_le (show (0:R)≤7 by grind)
      grind
    have hwA : A x≤w := by
      have t := sq_nonneg (a := 1-x)
      unfold A
      grind
    have hwp : 0<w := by
      have t := mul_pos (show 0<1-x by grind) (show 0<1+x by grind)
      grind
    have hd : 0<geometricD x y2 := by
      have := sq_nonneg (a := x)
      unfold geometricD
      grind
    have hRad := geometric_rad hx0 hw hq hrs
    have hb : ∀ RB : R, RB≤2*(1+s)^2*B0 →
        2*(1+s)^2*W≤ell*RB → W≤ell*B0 := by
      intro RB hRB hbW
      have hden := mul_pos (show 0<1+s by grind) (show 0<1+s by grind)
      have := mul_le_mul_of_nonneg_left hRB he0
      apply (mul_le_mul_iff_of_pos_left (show 0<2*(1+s)^2 by grind)).mp
      grind
    have main : W≤ell*B0 := by
      by_cases hsg : 0≤rq
      · have hb' := positive_input hx0 hy hw hwp hq hrq (hJp hsg) hp
        by_cases hxs : x≤s
        · obtain ⟨RL,hRL,hRLs,hRLb⟩ := low hxs
          have hrRL := root_at_defect_bound hx0 hwL hRL hRad hRLs
          have h1 := low_region (show 1≤4*x by grind) (show 8*x≤7 by grind)
            hlcap hwp hwA hwL hwe hr hRL hrRL hb'
          have h2 := mul_le_mul_of_nonneg_left hRLb he0
          apply (mul_le_mul_iff_of_pos_left (show (0:R)<3 by grind)).mp
          grind
        · obtain ⟨RB,hRB,hRBs,hRBb⟩ := bulk
          have hqnn := mul_nonneg hsg (show 0≤geometricD x y2 by grind)
          have hw2 : w≤2*(1-x^2) := by grind
          exact hb RB hRBb (bulk_positive_region hs0 (by grind) hx hlmax hwL hwp hwA
            hw2 hwe hr hRad hRB hRBs hW hb')
      · obtain ⟨RB,hRB,hRBs,hRBb⟩ := bulk
        have hsn : rq<0 := by grind
        have hqneg := mul_neg_of_neg_of_pos hsn hd
        have hsx : s≤x := by
          apply root_le (show 0≤x by grind)
          grind
        have hn := negative_input hx0 hq hrq (hJn hsn) hp
        exact hb RB hRBb (bulk_negative_region hs0 hsx (by grind) hlmax hwL
          (by grind) (by grind) hr hRad hRB hRBs hW hn)
    grind

#print axioms PPT.D5.Primitive.primitive_certificate

end PPT.D5.Primitive


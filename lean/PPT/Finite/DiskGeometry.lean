import PPT.Finite.Disk

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Scalar Cayley bounds on the auxiliary disk

Write x = |Re λ|, y = (Im λ)², w = |ζ|². The formulas for the
squared modulus and real part do not depend on the sign convention.
The middle estimate is obtained by completing one square. The
root-dependent denominator is increasing for 0 < x ≤ 7/10, so one
does not need differentiation or concavity of that denominator.
-/
namespace Geometry

def defect (x y w : R) := 1+w-x*x+y
def numerator (x y : R) := 1+x*x+y-2*x
def denominator (x y : R) := 1+x*x+y+2*x
def qnorm (x y : R) := numerator x y / denominator x y
def qreal (x y : R) := (1-x*x-y) / denominator x y

structure Sector (a U x y w : R) : Prop where
  pos : 0 < a
  cutoff : a ≤ 7/10
  real : a ≤ x
  imaginary : 0 ≤ y
  radius : Bound w U
  disk : x*x+y ≤ 1+w

variable {a U x y w : R}

theorem Sector.base (s : Sector a U x y w) :
    0 < denominator x y ∧ 0 ≤ numerator x y ∧ 0 ≤ defect x y w := by
  obtain ⟨_,_,_,_,_,_⟩ := s
  have := sq_nonneg (a := x-1)
  unfold denominator numerator defect
  grind

theorem Sector.phase_bound (s : Sector a U x y w) :
    qnorm x y ≤ phase a U ∧ -U/(2+U+2*a) ≤ qreal x y := by
  have hd := s.base.1
  obtain ⟨ha,_,hx,_,⟨hw,hu⟩,hs⟩ := s
  have hp : 0 < 2+U+2*a := by grind
  have hh := mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ 2+U by grind)
  have hh' := mul_nonneg (show 0 ≤ 1+U-x*x-y by grind) (show 0 ≤ a by grind)
  have h1 := mul_nonneg (show 0 ≤ 1+U-x*x-y by grind) (show 0 ≤ 1+a by grind)
  have h2 := mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ U by grind)
  unfold qnorm phase qreal
  constructor
  · rw [div_le hd,Field.div_mul,le_div hp]
    unfold numerator denominator
    grind
  · rw [div_le hp,Field.div_mul,le_div hd]
    unfold denominator
    grind

theorem Sector.above_one (s : Sector a U x y w) (hx : 1 ≤ x)
    {B : R} (hB : 204/1000 ≤ B) :
    qnorm x y ≤ B*defect x y w+w^2/16 := by
  obtain ⟨hd,hn,hf⟩ := s.base
  obtain ⟨_,_,_,hy,_,hxy⟩ := s
  have hx2 := sq_nonneg (a := x-1)
  have hs := le_sq (show 0 ≤ 2*(x-1) by grind) (show 2*(x-1) ≤ w by grind)
  have hu : numerator x y ≤ w^2/4+defect x y w/2 := by
    unfold numerator defect
    grind
  have hm := mul_le_mul_of_nonneg_right hB hf
  have hh : 4 ≤ denominator x y := by unfold denominator; grind
  have hq := sq_nonneg (a := w)
  have hb : 0 ≤ B*defect x y w+w^2/16 := by grind
  have := mul_le_mul_of_nonneg_left hh hb
  unfold qnorm
  rw [div_le hd]
  grind

theorem Sector.near_one (s : Sector a U x y w) (hx : 7/10 ≤ x) (hx1 : x ≤ 1)
    {B : R} (hB : 204/1000 ≤ B) :
    qnorm x y ≤ B*defect x y w+w^2/16 := by
  obtain ⟨hd,hn,hf⟩ := s.base
  obtain ⟨_,_,_,hy,⟨hw,_⟩,hxy⟩ := s
  have h1 := mul_nonneg (show 0 ≤ 1-x by grind) hw
  have h2 := mul_le_mul_of_nonneg_left hxy (show 0 ≤ x by grind)
  have h3 : numerator x y*(1+x) ≤ defect x y w := by
    unfold numerator defect
    grind
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:R) ≤ 204/1000 by grind)
  have h5 := mul_le_mul_of_nonneg_right hB hf
  have h6 := mul_le_mul_of_nonneg_right (show 17/10 ≤ 1+x by grind) hn
  have h7 : (17/10)^2 ≤ denominator x y := by
    have := le_sq (show (0:R) ≤ 17/10 by grind) (show 17/10 ≤ 1+x by grind)
    unfold denominator
    grind
  have h8 := sq_nonneg (a := w)
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ B*defect x y w+w^2/16 by grind)
  unfold qnorm
  rw [div_le hd]
  grind

variable [Roots R]
open Roots

def divisor (x : R) := 4*x*(1+root ((1-x)/2))^2

theorem root_range {a : R} (ha : 0 < a) (ha' : a ≤ 7/10) :
    3/8 ≤ root ((1-a)/2) ∧ root ((1-a)/2) ≤ 1 := by
  have he := sq ((1-a)/2) (by grind)
  exact ⟨PPT.Finite.of_sq (nn _) (by grind),PPT.Finite.of_sq (by grind) (by grind)⟩

theorem divisor_mono (ha : 0 < a) (hax : a ≤ x) (hx : x ≤ 7/10) :
    0 < divisor a ∧ divisor a ≤ divisor x := by
  let u := root ((1-x)/2)
  let v := root ((1-a)/2)
  obtain ⟨hu,hu'⟩ : 3/8 ≤ u ∧ u ≤ 1 := root_range (by grind) hx
  obtain ⟨hv,hv'⟩ : 3/8 ≤ v ∧ v ≤ 1 := root_range ha (by grind)
  have hu2 : u^2 = (1-x)/2 := sq _ (by grind)
  have hv2 : v^2 = (1-a)/2 := sq _ (by grind)
  have huv : u ≤ v := PPT.Finite.of_sq (by grind) (by grind)
  have hs := le_sq (show (0:R) ≤ 11/8 by grind) (show 11/8 ≤ 1+u by grind)
  have hh := mul_nonneg (show 0 ≤ 2*(u+v)-3/2 by grind) (sq_nonneg (a := 1+u))
  have hl := mul_le_mul_of_nonneg_left (show 2+u+v ≤ 4 by grind) (show 0 ≤ a by grind)
  have hk : 0 ≤ 2*(u+v)*(1+u)^2-a*(2+u+v) := by grind
  have hp := mul_nonneg (show 0 ≤ v-u by grind) hk
  have he : x-a = 2*(v-u)*(v+u) := by grind
  have := congrArg (fun q => q*(1+u)^2) he
  change 0 < 4*a*(1+v)^2 ∧ 4*a*(1+v)^2 ≤ 4*x*(1+u)^2
  exact ⟨mul_pos (by grind) (sq_pos (by grind)),by grind⟩


theorem divisor_square {t : R} (hx : x ≤ 1) (ht : t = 1-x*x+y) :
    t*denominator x y-divisor x*numerator x y =
      (t-4*x*root ((1-x)/2)*(1+root ((1-x)/2)))^2 := by
  let u := root ((1-x)/2)
  have he : u^2 = (1-x)/2 := sq _ (by grind)
  have he' : x = 1-2*u^2 := by grind
  have hn : numerator x y = t-2*x*(1-x) := by unfold numerator; grind
  have hd : denominator x y = t+2*x*(1+x) := by unfold denominator; grind
  rw [hn,hd]
  change t*(t+2*x*(1+x))-4*x*(1+u)^2*(t-2*x*(1-x)) = (t-4*x*u*(1+u))^2
  rw [he']
  grind

theorem Sector.small (s : Sector a U x y w) (hx : x ≤ 7/10) :
    qnorm x y ≤ coef a*defect x y w+w^2/16 := by
  obtain ⟨hd,hn,hf⟩ := s.base
  obtain ⟨ha,_,hax,_,⟨hw,_⟩,_⟩ := s
  obtain ⟨hp,hq⟩ := divisor_mono ha hax hx
  have he := divisor_square (y := y) (show x ≤ 1 by grind) rfl
  have hsq : 0 ≤ (1-x*x+y)*denominator x y - divisor x*numerator x y := by
    rw [he]; exact sq_nonneg
  have hh := mul_le_mul_of_nonneg_right hq hn
  have ht := mul_le_mul_of_nonneg_right (show 1-x*x+y ≤ defect x y w by
    unfold defect; grind) (show 0 ≤ denominator x y by grind)
  have he' : qnorm x y ≤ (1/divisor a)*defect x y w := by
    unfold qnorm
    rw [div_le hd,Field.div_mul,Field.div_mul,le_div hp]
    grind
  have hcoef : 1/divisor a ≤ coef a := by
    unfold coef divisor larger
    split <;> grind
  have := mul_le_mul_of_nonneg_right hcoef hf
  have := sq_nonneg (a := w)
  grind

theorem coef_lower (a : R) : 204/1000 ≤ coef a := by
  unfold coef larger
  split <;> grind

/-- All three inequalities in (16), including the optional improvement
whenever the single defect is at most the supplied bound. -/
theorem cayley_bounds (s : Sector a U x y w) :
    qnorm x y ≤ phase a U ∧ -U/(2+U+2*a) ≤ qreal x y ∧
    qnorm x y ≤ coef a*defect x y w+w^2/16 ∧
    (∀ L, defect x y w ≤ L → qnorm x y ≤ cap a U (coef a) (some L)) := by
  have hh : qnorm x y ≤ coef a*defect x y w+w^2/16 := by
    by_cases h : x ≤ 7/10
    · exact s.small h
    by_cases h' : x ≤ 1
    · exact s.near_one (by grind) h' (coef_lower a)
    · exact s.above_one (by grind) (coef_lower a)
  obtain ⟨hp,hr⟩ := s.phase_bound
  refine ⟨hp,hr,hh,?_⟩
  intro L hL
  have hB := coef_lower a
  have h1 := mul_le_mul_of_nonneg_left hL (show 0 ≤ coef a by grind)
  have h2 := s.radius.sq.le
  unfold cap
  simp only [smaller]
  split <;> grind

end Geometry

end
end PPT.Finite

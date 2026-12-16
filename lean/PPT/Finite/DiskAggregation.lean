import PPT.Finite.DiskWeights
import PPT.Finite.Spectral

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# From individual disk estimates to the mixed energy bounds

Here H(i) is the individual left side of (15), divided by d² as in
the paper. It need not be nonnegative. Only weights, the disk factor
and the squared radius are used as nonnegative multipliers.
-/
namespace Geometry
open PPT.Analytic

variable {I : Type w} {L : List I} {w c e t t' H : I → R}
variable {β δ C D m x Q a ρ off W : R} {d v : Nat}

theorem weighted_center {K : R} (hw : ∀ i ∈ L, 0 ≤ w i) (hs : total L w = β)
    (hc : ∀ i ∈ L, sqNorm (c i) (e i) ≤ K) :
    wNorm L w c e ≤ β*K := by
  rw [← hs,← total_scale_right]
  exact total_mono L (fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (hw i hi))

theorem divide_center (hQ : 0 < Q) (hc : wNorm L w c e ≤ W) :
    wNorm L w (fun i => c i/Q) (fun i => -(e i/Q)) ≤ W/(Q*Q) := by
  rw [le_div (mul_pos hQ hQ)]
  refine le_trans ?_ hc
  unfold wNorm
  rw [← total_scale_right]
  apply total_mono
  intro i _
  have hn : Q ≠ 0 := by grind
  have ha := congrArg (fun z => w i*z^2) (Field.div_mul_cancel (x := c i) hn)
  have hb := congrArg (fun z => w i*z^2) (Field.div_mul_cancel (x := e i) hn)
  unfold sqNorm
  grind

/-- Linearity in R₀²=ρ+|o|², keeping the signed energies intact. -/
theorem weighted_estimate {F : R} (hw : ∀ i ∈ L, 0 ≤ w i) (hs : total L w = β)
    (hH : β*C ≤ total L (fun i => w i*H i)) (hF : 0 ≤ F)
    (hW : wNorm L w c e ≤ W)
    (h : ∀ i ∈ L, H i*(D*ρ)^2 ≤ F*(ρ+sqNorm (c i) (e i))) :
    2*β*C*(D*ρ)^2 ≤ 2*F*(β*ρ+W) := by
  have he : total L (fun i => w i*H i)*(D*ρ)^2 ≤
      F*(total L w*ρ + wNorm L w c e) := by
    unfold wNorm
    rw [← total_scale_right,← total_scale_right,← total_add,← total_scale]
    apply total_mono
    intro i hi
    have := mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    grind
  rw [hs] at he
  have := mul_le_mul_of_nonneg_right hH (sq_nonneg (a := D*ρ))
  have := mul_le_mul_of_nonneg_left hW hF
  grind

variable [Roots R]
open Roots

def diskFactor (D δ a ρ off : R) (limit : Option R) :=
  let U := outerRadius ρ off
  let z := cap a U (coef a) limit
  (73/10+87/10*z)/(1-z)*((coef a*(δ+D*ρ)+D*U*ρ/16)/gap a U)^2

theorem factor_nonnegative {limit : Option R} (ha : 0 < a) (ha' : a ≤ 7/10)
    (hl : ∀ l, limit = some l → 0 ≤ l) :
    0 ≤ diskFactor D δ a ρ off limit := by
  let U := outerRadius ρ off
  have hu : 0 ≤ U := sq_nonneg
  have hpa : 0 < 2+U+2*a := by grind
  have h0 : 0 ≤ phase a U := nn_div (by grind) hpa
  have h1 : phase a U < 1 := by
    unfold phase
    rw [Field.div_eq_mul_inv,mul_inv_lt_iff_lt_mul _ _ hpa]
    grind
  have hz : 0 ≤ cap a U (coef a) limit ∧ cap a U (coef a) limit < 1 := by
    cases limit with
    | none => exact ⟨h0,h1⟩
    | some l =>
      have hb := coef_lower a
      have hh := mul_nonneg (show 0 ≤ coef a by grind) (hl l rfl)
      have := mul_nonneg hu hu
      simp only [cap,smaller]
      split <;> grind
  unfold diskFactor
  dsimp only
  apply mul_nonneg _ sq_nonneg
  exact nn_div (by change 0 ≤ 73/10+87/10*cap a U (coef a) limit; grind)
    (by change 0 < 1-cap a U (coef a) limit; grind)

theorem weighted_offset {z : R} (hd : 6 ≤ (d:R)) (hβ : β ≤ 1) (hm : 0 ≤ m)
    (hx : z^2 ≤ m*m) (hw : ∀ i ∈ L, 0 ≤ w i) (hs : total L w = β)
    (hK : ∀ i ∈ L, sqNorm (c i) (e i) ≤ majorK (d:R) δ)
    (ho : d%2 = 1 → 0 ≤ m*m-(1-δ) ∧
      wNorm L w t t' ≤ (1-β)*(m*m-(1-δ)) ∧
      ∀ i ∈ L, ∀ u v, 1+sqNorm u v-(z+direction u v (t i) (t' i))^2 ≤
        δ+2*(d:R)*sqNorm u v-2*direction u v (c i) (e i)) :
    wNorm L w (fun i => c i/(2*d)) (fun i => -(e i/(2*d))) ≤
      weighted d β δ m/(4*d*d) := by
  have hn : (4:R)*d*d = (2*(d:R))*(2*d) := by grind
  rw [hn]
  apply divide_center (show (0:R) < 2*d by grind)
  have hh := weighted_center hw hs hK
  unfold weighted
  dsimp only
  split
  next hd' =>
    obtain ⟨hΔ,ht,hc⟩ := ho hd'
    have hbound := weighted_odd hd hβ hm hx hΔ hw hs ht
      (fun i hi => odd_center hd hx (hc i hi))
    unfold smaller
    split <;> assumption
  next => exact hh


/-- Inputs for the first family of disks: the common analytic bound
(15) applied to each letter separately, plus the tail trace constraints.
The odd case assumes the lower and upper defect bounds for all ζ,
rather than the improved quadratic center bound itself. -/
def FirstLetters (d : Nat) (β δ x m C : R) : Prop :=
  let D := (d:R)
  ∃ (I : Type) (L : List I) (w c e t t' H : I → R) (z : R),
    z^2 = x^2 ∧ (∀ i ∈ L, 0 ≤ w i) ∧ total L w = β ∧
    β*C ≤ total L (fun i => w i*H i) ∧
    (∀ i ∈ L, sqNorm (c i) (e i) ≤ majorK D δ) ∧
    (d%2 = 1 → wNorm L w t t' ≤ (1-β)*(m*m-(1-δ)) ∧
      ∀ i ∈ L, ∀ u v, 1+sqNorm u v-(z+direction u v (t i) (t' i))^2 ≤
        δ+2*D*sqNorm u v-2*direction u v (c i) (e i)) ∧
    (∀ a ρ : R, 0 < a → a ≤ 7/10 → 0 < ρ → 2*D*ρ+δ ≤ 1-a*a →
      ∀ i ∈ L, H i*(D*ρ)^2 ≤
        diskFactor D δ a ρ (root (majorK D δ)/(2*D)) (some (1-a*a)) *
          (ρ+sqNorm (c i/(2*D)) (-(e i/(2*D)))))

/-- Inputs for the balanced six-dimensional case after the change of
tail letters. The bound (19) is assumed on every new direction. -/
def SecondLetters (d v : Nat) (β δ x m C : R) : Prop :=
  let D := (d:R)
  let T := tailT D β (m*m-x*x)
  d = 6 → v = 0 →
    ∃ (I : Type) (L : List I) (w c e t t' H : I → R) (z : R),
      z^2 = x^2 ∧ (∀ i ∈ L, 0 ≤ w i) ∧ total L w = β ∧
      β*C ≤ total L (fun i => w i*H i) ∧
      (∀ i ∈ L, sqNorm (c i) (e i) ≤ majorK D δ) ∧
      (∀ i ∈ L, sqNorm (t i) (t' i) ≤ T^2) ∧
      (∀ a k Q ρ : R, 0 < a → a ≤ 7/10 → 0 < k → 0 < Q → 0 < ρ →
        threshold D k T ≤ Q → ρ*Q ≤ margin a k δ x →
        ∀ i ∈ L, H i*(D*ρ)^2 ≤
          diskFactor D δ a ρ ((root (majorK D δ)+(1+k)*x*T)/Q) none *
            (ρ+sqNorm ((c i-(1+k)*z*t i)/Q) ((e i-(1+k)*z*t' i)/Q)))

theorem first_aggregate (s : Controls R d v) (hd : 6 ≤ d) (hp : v%2 = d%2)
    (h : FirstLetters d s.β s.δ s.x s.m C) :
    ∀ a ρ : R, 0 < a → a ≤ 7/10 → 0 < ρ → 2*(d:R)*ρ+s.δ ≤ 1-a*a →
      2*s.β*C*((d:R)*ρ)^2 ≤ diskCost (d:R) s.δ s.β a ρ
        (root (majorK (d:R) s.δ)/(2*d)) (weighted d s.β s.δ s.m/(4*d*d)) (some (1-a*a)) := by
  obtain ⟨I,L,w,c,e,t,t',H,z,hz,hw,hs,hH,hK,ho,hD⟩ := h
  have hd' := six (R := R) hd
  have hb : s.β ≤ 1 := by refine le_trans s.beta.2 ?_; rw [div_le (by grind)]; grind
  have hm := le_trans s.realTrace.1 s.magnitude
  have hx : z^2 ≤ s.m*s.m := by have := le_sq s.realTrace.1 s.magnitude; grind
  have hW := weighted_offset (t := t) (t' := t') hd' hb hm hx hw hs hK (fun hod =>
    ⟨by have := s.odd hod hp; grind,ho hod⟩)
  intro a ρ ha ha1 hr hmargin
  have hl : ∀ l, some (1-a*a) = some l → (0:R) ≤ l := by
    intro l he
    have := s.delta.1
    have := mul_pos (show 0 < 2*(d:R) by grind) hr
    grind
  exact weighted_estimate hw hs hH (factor_nonnegative ha ha1 hl) hW (hD a ρ ha ha1 hr hmargin)

theorem second_aggregate (s : Controls R d v)
    (h : SecondLetters d v s.β s.δ s.x s.m C)
    (hd : d = 6) (hv : v = 0) :
    let D := (d:R)
    let T := tailT D s.β (s.m*s.m-s.x*s.x)
    ∀ a k Q ρ : R, 0 < a → a ≤ 7/10 → 0 < k → 0 < Q → 0 < ρ →
      threshold D k T ≤ Q → ρ*Q ≤ margin a k s.δ s.x →
      let off := (root (majorK D s.δ)+(1+k)*s.x*T)/Q
      2*s.β*C*(D*ρ)^2 ≤ diskCost D s.δ s.β a ρ off (s.β*off*off) none := by
  obtain ⟨I,L,w,c,e,t,t',H,z,hz,hw,hs,hH,hK,ht,hD⟩ := h hd hv
  intro D T a k Q ρ ha ha1 hk hQ hr hth hmr off
  have hT : 0 ≤ T := by
    unfold T tailT
    split
    · exact natCast_nonneg
    · unfold smaller; split
      · exact natCast_nonneg
      · exact nn _
  let f := fun i => (c i-(1+k)*z*t i)/Q
  let g := fun i => (e i-(1+k)*z*t' i)/Q
  have hc : ∀ i ∈ L, sqNorm (f i) (g i) ≤ off^2 := by
    intro i hi
    have hh := hK i hi
    have hh' : sqNorm (c i) (e i) ≤ (root (majorK D s.δ))^2 := by
      rw [sq _ (le_trans (sqNorm_nn _ _) hh)]
      exact hh
    exact center_bound hQ (displaced_center hk s.realTrace.1 hz hT (ht i hi) (nn _) hh')
  have hW : wNorm L w f g ≤ s.β*off*off := by have := weighted_center hw hs hc; grind
  exact weighted_estimate hw hs hH (factor_nonnegative ha ha1 (by intro l hl; contradiction))
    hW (hD a k Q ρ ha ha1 hk hQ hr hth hmr)

theorem estimates_of_letters (s : Controls R d v) (hd : 6 ≤ d) (hp : v%2 = d%2)
    (hdet : let D := (d:R)
            let t := root (1-s.δ)
            let r := mixedRadius D (s.m*s.m-s.x*s.x) s.δ
            2*s.β*C ≤ 2*s.β*price d (majorJ D r (moment (1-s.δ) t) s.δ s.m (root t)))
    (h1 : FirstLetters d s.β s.δ s.x s.m C)
    (h2 : SecondLetters d v s.β s.δ s.x s.m C) :
    MixedEstimates d v s.β s.δ s.x s.m C :=
  ⟨hdet,first_aggregate s hd hp h1,second_aggregate s h2⟩


/-- End point of the finite branch using chart estimates on individual
tail letters. The analytic input (15) and the equalizing change of
basis for (19) are still required; their weighted consequences are not. -/
theorem finite_letter_exclusion {μ r : R} {z y ε : I → R}
    (hd : 6 ≤ d) (hd' : d ≤ 31) (hv : v ≤ d) (hpar : v%2 = d%2)
    (hδ : δ ≤ (d:R)) (hx : 0 ≤ x) (hμ : x ≤ μ*d)
    (hp : WeightedPencil (1/(d:R)) (ratio (d:R)) β (1-δ) μ)
    (hL : DiskData (1/(d:R)) (1-δ) r L z y) (he : SignData v x L ε z)
    (hS : SpectralPressure d v β δ C)
    (hdet : let D := (d:R)
            let m := traceBudget D β δ
            let t := root (1-δ)
            let r := mixedRadius D (m*m-x*x) δ
            2*β*C ≤ 2*β*price d (majorJ D r (moment (1-δ) t) δ m (root t)))
    (h1 : FirstLetters d β δ x (traceBudget (d:R) β δ) C)
    (h2 : SecondLetters d v β δ x (traceBudget (d:R) β δ) C) : False := by
  obtain ⟨s,hb,hs,hx',hm⟩ := controls_of_spectrum hd hδ hx hμ hp hL he
  refine finite_weighted_exclusion hd hd' hv hpar hδ hx hμ hp hL he hS ?_
  rw [← hm,← hb,← hs,← hx']
  apply estimates_of_letters s hd hpar
  · rw [hb,hs,hx',hm]; exact hdet
  · rw [hb,hs,hx',hm]; exact h1
  · rw [hb,hs,hx',hm]; exact h2

end Geometry

end
end PPT.Finite

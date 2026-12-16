import PPT.Finite.PhaseSectors

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Interface for the individual disk estimate (15)

The hypothesis below concerns one matrix and one arbitrary disk. Both
choices of center and radius, including the optional defect cap, will
be supplied from the underlying matrix test.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Geometry Roots
variable {K : Type} [Field K] [Hermitian K] {n m : Nat}
variable {Q ρ a k T H : R} [Roots R]

def DiskEstimate (L : Coordinates K R) (D B : Matrix n K) (H : R) : Prop :=
  ∀ (a ρ c e Q off : R) (limit : Option R),
    0 < a → a ≤ 7/10 → 0 < ρ → 0 < Q → 0 ≤ off →
    sqNorm (c/Q) (e/Q) ≤ off^2 →
    (∀ l, limit = some l → 0 ≤ l) →
    (∀ r : K, onChart (L.re r) (L.im r) c e Q ρ →
      (∀ l, limit = some l → loss L (shifted D B r) (1+L.re (sq r)) ≤ l) ∧
      ∀ z, HasEigenvalue (shifted D B r) z →
        Sector a (outerRadius ρ off) (magnitude (L.re z)) ((L.im z)^2) (sqNorm (L.re r) (L.im r))) →
    H*((n:R)*ρ)^2 ≤ diskFactor (n:R) (PPT.Inertia.defect L D) a ρ off limit *
      (ρ+sqNorm (c/Q) (e/Q))

variable {L : Coordinates K R} {Y : Fin (m+1) → Matrix n K} {B : Matrix n K}

theorem first_estimate (h : Tail L Y B) (disk : DiskTest Y) (alg : EigenvalueExists K)
    (hd : 6 ≤ n) (ha : 0 < a) (ha1 : a ≤ 7/10) (hr : 0 < ρ)
    (hmargin : 2*(n:R)*ρ+PPT.Inertia.defect L (Y 0) ≤ 1-a*a)
    (hK : norm (read L (center (Y 0) B)) ≤ majorK (n:R) (PPT.Inertia.defect L (Y 0)))
    (hest : DiskEstimate L (Y 0) B H) :
    let δ := PPT.Inertia.defect L (Y 0)
    let w := read L (center (Y 0) B)
    H*((n:R)*ρ)^2 ≤ diskFactor (n:R) δ a ρ (root (majorK (n:R) δ)/(2*(n:R))) (some (1-a*a)) *
      (ρ+sqNorm (w.re/(2*(n:R))) (-(w.im/(2*(n:R))))) := by
  let c := L.re (center (Y 0) B)
  let e := L.im (center (Y 0) B)
  let K₀ := majorK (n:R) (PPT.Inertia.defect L (Y 0))
  have hD := PPT.Finite.six (R := R) hd
  have hp : 0 < 2*(n:R) := by grind
  have h0 := le_trans (norm_nn _) hK
  have hb : sqNorm c e ≤ (root K₀)^2 := by rw [sq _ h0]; exact hK
  have hh := hest a ρ c e (2*(n:R)) (root K₀/(2*(n:R))) (some (1-a*a)) ha ha1 hr hp
    (nn_div (nn _) hp) (center_bound hp hb)
    (fun l hl => by
      have := le_sq (show 0 ≤ a by grind) ha1
      grind)
    (fun r hrd => by
      constructor
      · intro l hl
        have hΛ := h.loss_upper disk alg r
        have hv := (onChart_iff hp).mp hrd
        rw [L.norm] at hΛ ⊢
        unfold c e sqNorm at hv
        grind
      · exact fun z hz => (h.first_sector disk alg hd ha ha1 hr hmargin hK r z hrd hz).1)
  have he : sqNorm (c/(2*(n:R))) (-(e/(2*(n:R)))) =
      sqNorm (c/(2*(n:R))) (e/(2*(n:R))) := by unfold sqNorm; grind
  dsimp only
  rw [← he] at hh
  exact hh


theorem second_estimate (h : Tail L Y B) (disk : DiskTest Y) (alg : EigenvalueExists K)
    (hn : n%2=0) (ha : 0 < a) (ha1 : a ≤ 7/10)
    (hk : 0 < k) (hQ : 0 < Q) (hr : 0 < ρ)
    (hm : ρ*Q ≤ margin a k (PPT.Inertia.defect L (Y 0)) (realTrace L (Y 0)))
    (ht : threshold (n:R) k T ≤ Q)
    (hT : 0 ≤ T) (ht' : norm (read L (tr (Frame.fin n) B)) ≤ T^2)
    (hK : norm (read L (center (Y 0) B)) ≤ majorK (n:R) (PPT.Inertia.defect L (Y 0)))
    (hest : DiskEstimate L (Y 0) B H) :
    let δ := PPT.Inertia.defect L (Y 0)
    let w := read L (center (Y 0) B)
    let t := read L (tr (Frame.fin n) B)
    let z := L.re (tr (Frame.fin n) (Y 0))
    let off := (root (majorK (n:R) δ)+(1+k)*realTrace L (Y 0)*T)/Q
    H*((n:R)*ρ)^2 ≤ diskFactor (n:R) δ a ρ off none *
      (ρ+sqNorm ((w.re-(1+k)*z*t.re)/Q) ((w.im-(1+k)*z*t.im)/Q)) := by
  let z := L.re (tr (Frame.fin n) (Y 0))
  let t := read L (tr (Frame.fin n) B)
  let w := read L (center (Y 0) B)
  let K₀ := majorK (n:R) (PPT.Inertia.defect L (Y 0))
  have h0 := le_trans (norm_nn _) hK
  have he : sqNorm w.re w.im ≤ (root K₀)^2 := by rw [sq _ h0]; exact hK
  obtain ⟨hx,_,_,hz,_⟩ := magnitude_laws z
  have hb := center_bound hQ
      (displaced_center hk hx hz.symm hT (t := t.re) (t' := t.im) ht' (nn _) he)
  have hoff : 0 ≤ (root K₀+(1+k)*magnitude z*T)/Q := by
    apply nn_div _ hQ
    have := nn K₀
    have := mul_nonneg (mul_nonneg (show 0 ≤ 1+k by grind) hx) hT
    grind
  exact hest a ρ _ _ Q _ none ha ha1 hr hQ hoff hb (by intro l hl; contradiction)
    (fun r hrd => ⟨by intro l hl; contradiction, fun u hu =>
      h.second_sector disk alg hn ha ha1 hk hQ hr hm ht hT ht' hK r u hrd hu⟩)

end Phase

end
end PPT.Finite

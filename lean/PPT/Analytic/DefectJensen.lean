import PPT.Analytic.Sums

/-!
# An alternative to weighted Hölder in the two inverse determinant moments

The finite averaging step follows from convexity of the exponential and
paired comparison of the normalized even/odd logarithm profiles. No
fractional powers of the individual reciprocal factors are needed.
-/

namespace PPT.Analytic.DefectConcentration
open Lean.Grind Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I : Type v}

def Convex (F : R → R) : Prop :=
  ∀ a x y : R, 0 ≤ a → a ≤ 1 → F (a*x+(1-a)*y) ≤ a*F x+(1-a)*F y

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem total_vanish (s : List I) (f : I → R) (h : ∀ i ∈ s, f i = 0) :
    total s f = 0 := by
  induction s with
  | nil => exact total_nil _
  | cons i s ih =>
    rw [total_cons,h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    grind

theorem finite_jensen (F : R → R) (hF : Convex F) (s : List I) (w x : I → R)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : total s w = 1) :
    F (total s (fun i => w i*x i)) ≤ total s (fun i => w i*F (x i)) := by
  induction s generalizing w with
  | nil =>
    rw [total_nil] at hs
    grind
  | cons i s ih =>
    let r := total s w
    have hc : w i+r=1 := hs
    have hwi := hw i (by simp)
    have htail (j : I) (hj : j ∈ s) : 0 ≤ w j := hw j (List.mem_cons_of_mem _ hj)
    have hr : 0 ≤ r := total_nn s htail
    by_cases hz : r = 0
    · have hzero (j : I) (hj : j ∈ s) : w j = 0 := by
        have hupper := each_le_total s htail hj
        have := htail j hj
        change w j ≤ r at hupper
        grind
      have hkeep : w i = 1 := by grind
      simp only [total_cons,hkeep,Semiring.one_mul]
      have hleft := total_vanish s (fun i => w i*x i) (fun j hj => by rw [hzero j hj]; grind)
      have hright := total_vanish s (fun i => w i*F (x i)) (fun j hj => by rw [hzero j hj]; grind)
      rw [hleft,hright]
      grind
    · have hd : 0 < r := by grind
      have hi := Field.mul_inv_cancel hz
      have hn : 0 ≤ r⁻¹ := by
        apply cancel_pos hd
        grind
      let q := fun j => r⁻¹*w j
      have hq (j : I) (hj : j ∈ s) : 0 ≤ q j := mul_nonneg hn (htail j hj)
      have hqs : total s q = 1 := by
        unfold q
        rw [total_scale,Field.inv_mul_cancel hz]
      have hh := ih q hq hqs
      have hi' := hF (w i) (x i) (total s (fun j => q j*x j)) hwi (by grind)
      have ht (f : I → R) :
          r*total s (fun j => q j*f j) = total s (fun j => w j*f j) := by
        rw [← total_scale]
        apply congrArg (total _)
        funext j
        unfold q
        grind
      have hu := mul_le_mul_of_nonneg_left hh hr
      have h₁ := ht x
      have h₂ := ht (fun j => F (x j))
      simp only [total_cons]
      rw [← h₁,← h₂]
      rw [show r=1-w i by grind] at hu ⊢
      exact le_trans hi' (by grind)

def paired (F : R → R) (x y : R) := F (x+y)+F (x-y)

theorem paired_jensen (F : R → R) (hF : Convex F) (s : List I)
    (w x y : I → R) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : total s w=1) :
    paired F (total s (fun i => w i*x i)) (total s (fun i => w i*y i)) ≤
      total s (fun i => w i*paired F (x i) (y i)) := by
  have ha := finite_jensen F hF s w (fun i => x i+y i) hw hs
  have hb := finite_jensen F hF s w (fun i => x i-y i) hw hs
  have eq₁ : (fun i => w i*(x i+y i)) = fun i => w i*x i+w i*y i := by
    funext i; grind
  have eq₂ : (fun i => w i*(x i-y i)) = fun i => w i*x i-w i*y i := by
    funext i; grind
  have eq₃ : (fun i => w i*paired F (x i) (y i)) =
      fun i => w i*F (x i+y i)+w i*F (x i-y i) := by
    funext i; unfold paired; grind
  rw [eq₁,total_add] at ha
  rw [eq₂,total_sub] at hb
  rw [eq₃,total_add]
  unfold paired
  grind

/-- An even convex pair sum is monotone in absolute displacement.
This includes the case where the odd logarithm changes sign. -/
theorem paired_mono_odd (F : R → R) (hF : Convex F) {x y Y : R}
    (hy : -Y ≤ y) (hy' : y ≤ Y) :
    paired F x y ≤ paired F x Y := by
  have hY : 0 ≤ Y := by grind
  by_cases h : Y = 0
  · have hh : y=Y := by grind
    rw [hh]
    exact le_refl _
  have hn : (2:R)*Y ≠ 0 := by grind
  let a := (y+Y)/(2*Y)
  have he : a*(2*Y)=y+Y := Field.div_mul_cancel hn
  have hD : 0 < (2:R)*Y := mul_pos (show (0:R)<2 by grind) (show 0<Y by grind)
  have hA0 : 0 ≤ a := by
    apply cancel_pos hD
    grind
  have hA1 : a ≤ 1 := by
    apply cancel_pos hD
    grind
  have h₁ : a*(x+Y)+(1-a)*(x-Y)=x+y := by grind
  have h₂ : a*(x-Y)+(1-a)*(x+Y)=x-y := by grind
  have hh₁ := hF a (x+Y) (x-Y) hA0 hA1
  have hh₂ := hF a (x-Y) (x+Y) hA0 hA1
  rw [h₁] at hh₁
  rw [h₂] at hh₂
  unfold paired
  grind

/-- Apply finite Jensen to a paired logarithm profile and then enlarge
each even part and the absolute value of each odd part. -/
theorem paired_concentration (F : R → R) (hF : Convex F)
    (hm : ∀ x y, x ≤ y → F x ≤ F y) (s : List I)
    (w x y X Y : I → R) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : total s w=1)
    (hx : ∀ i ∈ s, x i ≤ X i)
    (hy : ∀ i ∈ s, -(Y i) ≤ y i ∧ y i ≤ Y i) :
    paired F (total s (fun i => w i*x i)) (total s (fun i => w i*y i)) ≤
      total s (fun i => w i*paired F (X i) (Y i)) := by
  apply le_trans (paired_jensen F hF s w x y hw hs)
  apply total_mono
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  apply le_trans (paired_mono_odd F hF (x:=x i) (hy i hi).1 (hy i hi).2)
  change F (x i+Y i)+F (x i-Y i) ≤ F (X i+Y i)+F (X i-Y i)
  have hh := hx i hi
  have h₁ := hm (x i+Y i) (X i+Y i) (by grind)
  have h₂ := hm (x i-Y i) (X i-Y i) (by grind)
  grind

end
end PPT.Analytic.DefectConcentration


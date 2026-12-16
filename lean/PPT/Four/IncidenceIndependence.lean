import PPT.Four.IncidenceAdapters

/-! Strict positivity ensures the two nonzero incidence vectors are
independent, so the adapted-frame inference does not strengthen the
conjugated product-intersection hypothesis. -/
namespace PPT.Four
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

def productVector (u : QA→ℂ) (w : QB→ℂ) : QA × QB → ℂ := fun p => u p.1*w p.2

theorem product_vector_nonzero {u : QA→ℂ} (hu : u≠0) {w : QB→ℂ} (hw : w≠0) :
    productVector u w≠0 := by
  have t : ∃ i, u i≠0 := by by_contra! h; exact hu (funext h)
  have z : ∃ i, w i≠0 := by by_contra! h; exact hw (funext h)
  obtain ⟨i,hi⟩ := t
  obtain ⟨j,hj⟩ := z
  intro E
  exact mul_ne_zero hi hj (congrFun E (i,j))

theorem cross_product_vector (R : FrameMat) (u v : QA→ℂ) (w : QB→ℂ) (j : QB) :
    productCross R u v w j = ∑ s, star (u s)*(R *ᵥ productVector v w) (s,j) := by
  simp only [productCross,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,productVector]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem cross_self_pair (R : FrameMat) (u : QA→ℂ) (w : QB→ℂ) :
    ∑ j, star (w j) * productCross R u u w j = star (productVector u w) ⬝ᵥ R *ᵥ productVector u w := by
  simp only [cross_product_vector, Finset.mul_sum, dotProduct, Pi.star_apply, productVector,
    Fintype.sum_prod_type, star_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem cross_self_not_zero {R : FrameMat} (hR : R.PosDef) {u : QA→ℂ} {w : QB→ℂ}
    (hu : u≠0) (hw : w≠0) : ∃ j, productCross R u u w j ≠ 0 := by
  by_contra! h
  have E := cross_self_pair R u w
  simp only [h,mul_zero,Finset.sum_const_zero] at E
  have h := hR.dotProduct_mulVec_pos (product_vector_nonzero hu hw)
  rw [← E] at h
  exact (lt_irrefl _ h).elim

theorem cross_add_smul (R : FrameMat) (u v x : QA→ℂ) (w : QB→ℂ) (a b : ℂ) (j : QB) :
    productCross R u (a • v + b • x) w j =
       a*productCross R u v w j+b*productCross R u x w j := by
  simp only [productCross,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_add]
  apply congrArg₂ (fun p q : ℂ => p+q) <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    apply Finset.sum_congr rfl <;> intro s _ <;>
    apply Finset.sum_congr rfl <;> intro t _ <;> ring

theorem cross_zero (R : FrameMat) (u : QA→ℂ) (w : QB→ℂ) (j : QB) :
    productCross R u 0 w j = 0 := by simp [productCross]

theorem pd_cross_implies_independent {R : FrameMat} (hR : R.PosDef)
    {u : Bool → QA→ℂ} {w : QB→ℂ} (hu : ∀ a, u a≠0) (hw : w≠0)
    (hc : ∀ a b, a≠b→∀ j, productCross R (u a) (u b) w j=0) : LinearIndependent ℂ u := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h
  have he : g false • u false + g true • u true = 0 := by
    simpa [Fintype.sum_bool,add_comm] using h
  obtain ⟨j,hj⟩ := cross_self_not_zero hR (hu false) hw
  have e := congrArg (fun z => productCross R (u false) z w j) he
  rw [cross_add_smul,cross_zero,hc false true (by decide),mul_zero,add_zero] at e
  have gf := (mul_eq_zero.mp e).resolve_right hj
  have hgt : g true • u true = 0 := by simpa [gf] using he
  have gt := (smul_eq_zero.mp hgt).resolve_right (hu true)
  intro b
  cases b
  · exact gf
  · exact gt

def OrdinaryProductGate : Prop := ∀ R : FrameMat, R.PosDef → (PPT.RankSplit.pt R).PosSemidef →
  ∃ (u : Bool → QA → ℂ) (w : QB→ℂ),
    (∀ a, u a≠0) ∧ w≠0 ∧ ∀ a b, a≠b→∀ j, productCross R (u a) (u b) w j=0

theorem ordinary_product_implies_linear_independence (gate : OrdinaryProductGate) : CommonProductGate := by
  intro R hR hΓ
  obtain ⟨u,w,hu,hw,hc⟩ := gate R hR hΓ
  exact ⟨u,w,pd_cross_implies_independent hR hu hw hc,hw,hc⟩

end
end PPT.Four

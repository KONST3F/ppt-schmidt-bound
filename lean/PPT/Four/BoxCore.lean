import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

namespace PPT.Four.BoxCore
open Finset MeasureTheory
open scoped BigOperators

theorem curvature_coeff_comm {R : Type*} [CommRing R] (x y z : R)
    (hx : x^4 = 0) (hy : y^4 = 0) (hz : z^3 = 0) :
    (-x+y+z)^4*(x-y+z)^4 = 80*x^3*y^3*z^2 := by
  have h6 : (x-y)^6 = -20*x^3*y^3 := by
    calc
      (x-y)^6 = x^4*(x^2-6*x*y+15*y^2) - 20*x^3*y^3 +
        y^4*(15*x^2-6*x*y+y^2) := by ring
      _ = _ := by simp [hx,hy]
  have h8 : (x-y)^8 = 0 := by
    calc
      (x-y)^8 = x^4*(x^4-8*x^3*y+28*x^2*y^2-56*x*y^3+70*y^4) +
        y^4*(-56*x^3*y+28*x^2*y^2-8*x*y^3+y^4) := by ring
      _ = _ := by simp [hx,hy]
  calc
    (-x+y+z)^4*(x-y+z)^4 =
        z^3*(z^5-4*z^3*(x-y)^2+6*z*(x-y)^4) -
         4*z^2*(x-y)^6+(x-y)^8 := by ring
    _ = _ := by rw [hz,h6,h8]; ring

theorem curvature_coeff {R : Type*} [Ring R] (x y z : R)
    (hxy : Commute x y) (hxz : Commute x z) (hyz : Commute y z)
    (hx : x^4 = 0) (hy : y^4 = 0) (hz : z^3 = 0) :
    (-x+y+z)^4*(x-y+z)^4 = 80*x^3*y^3*z^2 := by
  let S : Set R := {x,y,z}
  let K := Subring.closure S
  let hK : IsMulCommutative K := by
    apply Subring.isMulCommutative_closure
    intro i hi j hj _
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact Commute.refl _
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact Commute.refl _
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact Commute.refl _
  let : CommRing K := CommRing.mk hK.is_comm.comm
  let x' : K := ⟨x,Subring.subset_closure (by simp [S])⟩
  let y' : K := ⟨y,Subring.subset_closure (by simp [S])⟩
  let z' : K := ⟨z,Subring.subset_closure (by simp [S])⟩
  have hx' : x'^4 = 0 := Subtype.ext hx
  have hy' : y'^4 = 0 := Subtype.ext hy
  have hz' : z'^3 = 0 := Subtype.ext hz
  have hh := curvature_coeff_comm x' y' z' hx' hy' hz'
  exact congrArg Subtype.val hh

variable {R : Type*} [Ring R]
def DClosedEven (d : R →+ R) (x : R) : Prop :=
  ∀ p : R, d (x*p) = x*d p ∧ d (p*x) = d p*x

theorem dClosedEven_one (d : R →+ R) : DClosedEven d 1 := by
  intro p
  simp

theorem dClosedEven_mul (d : R →+ R) {x y : R}
    (hx : DClosedEven d x) (hy : DClosedEven d y) : DClosedEven d (x*y) := by
  intro p
  exact ⟨by rw [mul_assoc, (hx _).1, (hy _).1, mul_assoc],
    by rw [← mul_assoc, (hy _).2, (hx _).2, mul_assoc]⟩

theorem dClosedEven_prod (d : R →+ R) (l : List R) (h : ∀ x ∈ l, DClosedEven d x) :
    DClosedEven d l.prod := by
  induction l with
  | nil => exact dClosedEven_one d
  | cons a l ih =>
    exact dClosedEven_mul d (h _ (List.mem_cons_self ..))
      (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)))

/-- Telescoping step; for forms, only the listed even closed factors need commute through d. -/
theorem signed_correction_exists (d : R →+ R) (steps : List (R × R))
    (h : ∀ p ∈ steps, DClosedEven d p.1 ∧ DClosedEven d (p.1+d p.2)) :
    ∃ η : R, d η = (steps.map Prod.fst).prod - (steps.map (fun p => p.1+d p.2)).prod := by
  induction steps with
  | nil => exact ⟨0, by simp⟩
  | cons p l ih =>
    obtain ⟨η,hη⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hL : DClosedEven d ((l.map Prod.fst).prod) := dClosedEven_prod d _ (by
      intro c hc
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
      exact (h q (List.mem_cons_of_mem _ hq)).1)
    have hP := (h p (List.mem_cons_self ..)).2
    refine ⟨-(p.2 * (l.map Prod.fst).prod) + (p.1+d p.2)*η,?_⟩
    rw [map_add,map_neg,(hL _).2,(hP _).1,hη]
    simp only [List.map_cons,List.prod_cons]
    noncomm_ring

section Integral
variable {n : Nat}
local notation "E" => (Fin (n+1) → ℝ)

/-- The box FTC after matching opposite-face normal component values. -/
theorem zero_flux_box (a b : E) (hab : a ≤ b) (F : E → E) (F' : E → E →L[ℝ] E)
    (hc : ContinuousOn F (Set.Icc a b))
    (hd : ∀ x ∈ Set.univ.pi (fun i => Set.Ioo (a i) (b i)), HasFDerivAt F (F' x) x)
    (hi : IntegrableOn (fun x => ∑ i, F' x (Pi.single i 1) i) (Set.Icc a b))
    (hf : ∀ (i : Fin (n+1)) (x : Fin n → ℝ),
      x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
      F (Fin.insertNth (α := fun _ => ℝ) i (b i) x) i =
        F (Fin.insertNth (α := fun _ => ℝ) i (a i) x) i) :
    (∫ x in Set.Icc a b, ∑ i, F' x (Pi.single i 1) i) = 0 := by
  rw [MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hab F F'
    ∅ Set.countable_empty hc (by simpa using hd) hi]
  apply Finset.sum_eq_zero
  intro i _
  exact sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc (hf i))

theorem positive_box_integral (a b : E) (hab : ∀ i, a i < b i) (f : E → ℝ)
    (hi : IntegrableOn f (Set.Icc a b))
    (hn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hp : ∀ x ∈ Set.univ.pi (fun i => Set.Ioo (a i) (b i)), 0 < f x) :
    0 < ∫ x in Set.Icc a b, f x := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hn x hx
  apply (setIntegral_pos_iff_support_of_nonneg_ae hae hi).mpr
  let s : Set E := Set.univ.pi (fun i => Set.Ioo (a i) (b i))
  have hs : IsOpen s := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have he : s.Nonempty := by
    refine ⟨fun i => (a i+b i)/2,?_⟩
    intro i _
    constructor <;> linarith [hab i]
  have hsub : s ⊆ Function.support f ∩ Set.Icc a b := by
    intro x hx
    refine ⟨ne_of_gt (hp _ hx), ?_, ?_⟩
    · intro i
      exact ((Set.mem_pi.mp hx) i (Set.mem_univ _)).1.le
    · intro i
      exact ((Set.mem_pi.mp hx) i (Set.mem_univ _)).2.le
  exact (hs.measure_pos volume he).trans_le (measure_mono hsub)

end Integral
end PPT.Four.BoxCore

#print axioms PPT.Four.BoxCore.curvature_coeff
#print axioms PPT.Four.BoxCore.signed_correction_exists
#print axioms PPT.Four.BoxCore.zero_flux_box
#print axioms PPT.Four.BoxCore.positive_box_integral


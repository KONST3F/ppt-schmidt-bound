import PPT.Four.ExteriorGrading
import Mathlib.Tactic.NoncommRing

namespace PPT.Four.BoxStokes
open MeasureTheory
open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.PhaseConnection PPT.Four.ExteriorGrading
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

local notation "E₁₉" => (Fin 19 → ℝ)
local notation "L₁₉" => (Module.Dual ℝ E₁₉)
local notation "A₁₉" => (Form E₁₉ L₁₉)

theorem eval_list_prod {A B : Type*} [Monoid A] [Monoid B] (f : A →* B) (s : List A) :
    f s.prod = (s.map f).prod := by
  induction s with
  | nil => exact map_one f
  | cons a t ih => simp only [List.prod_cons,List.map_cons,map_mul,ih]

theorem list_prod_zero_from_mem {A : Type*} [MonoidWithZero A]
    (s : List A) (h : (0:A)∈s) : s.prod=0 := by
  induction s with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with hh|hh
    · simp [← hh]
    · simp [ih hh]

noncomputable def gluedPrimitive (a b c : A₁₉) (s : List (A₁₉×A₁₉)) : A₁₉ :=
  -(a*b*c*transgression s)

theorem top_derivative_raw
    (a b c : A₁₉)
    (ao : twist E₁₉ L₁₉ a = -a) (bo : twist E₁₉ L₁₉ b = -b) (co : twist E₁₉ L₁₉ c = -c)
    (s : List (A₁₉×A₁₉))
    (hEven : ∀ q∈s, IsEvenClosed q.1 ∧ IsEvenClosed (corrected q)) :
    D (gluedPrimitive a b c s) =
      a*b*c*((s.map Prod.fst).prod-(s.map corrected).prod) -
      (D a*b*c-a*D b*c+a*b*D c)*transgression s := by
  have hd (x y : A₁₉) : D (x*y) = D x*y + twist E₁₉ L₁₉ x * D y :=
    extD_mul E₁₉ L₁₉ axis coord x y
  have hn (x : A₁₉) : D (-x) = -D x := map_neg (D (n:=18)) x
  have nL (x y : A₁₉) : (-x)*y = -(x*y) := map_neg (LinearMap.mulRight ℝ y) x
  have nR (x y : A₁₉) : x*(-y) = -(x*y) := map_neg (LinearMap.mulLeft ℝ x) y
  have nn (x : A₁₉) : -(-x)=x := @neg_neg A₁₉ inferInstance x
  have n_add (x y : A₁₉) : -(x+y) = -y + -x := @neg_add_rev A₁₉ inferInstance x y
  have hθ : twist E₁₉ L₁₉ (a*b*c) = -(a*b*c) := by
    simp only [map_mul,ao,bo,co,nL,nR,nn]
  have hDθ : D (a*b*c) = D a*b*c-a*D b*c+a*b*D c := by
    rw [hd,hd,map_mul,ao,bo]
    simp only [add_mul,nL,nR,nn,sub_eq_add_neg]
  rw [gluedPrimitive,hn,hd,hDθ,hθ,D_transgression _ hEven,nL,n_add,nn,sub_eq_add_neg]
  exact (@sub_eq_add_neg A₁₉ inferInstance _ _).symm

theorem top_derivative_reduces
    (a b c : A₁₉)
    (ao : twist E₁₉ L₁₉ a = -a) (bo : twist E₁₉ L₁₉ b = -b) (co : twist E₁₉ L₁₉ c = -c)
    (s : List (A₁₉×A₁₉)) (hs : s.length=8) (p : E₁₉) (K : Submodule ℝ L₁₉)
    (hDim : Module.finrank ℝ K ≤ 16)
    (hH : AtGrade p K 2 (D a) ∧ AtGrade p K 2 (D b) ∧ AtGrade p K 2 (D c))
    (hEven : ∀ q∈s, IsEvenClosed q.1 ∧ IsEvenClosed (corrected q))
    (hGrade : ∀ q∈s, AtGrade p K 2 q.1 ∧ AtGrade p K 1 q.2
      ∧ AtGrade p K 2 (corrected q))
    (hPatch : ∃ q∈s, evalAt E₁₉ L₁₉ p (corrected q)=0) :
    evalAt E₁₉ L₁₉ p (D (gluedPrimitive a b c s)) =
      evalAt E₁₉ L₁₉ p (a*b*c*(s.map Prod.fst).prod) := by
  let η := transgression s
  have hg : AtGrade p K 15 η := by
    have hh := transgression_grade (p := p) (K := K) s hGrade
    rwa [hs] at hh
  have hvanish (x : A₁₉) (hx : AtGrade p K 2 x) :
      evalAt E₁₉ L₁₉ p (x*η)=0 :=
    wedgeSpan_vanish (show Module.finrank ℝ K < 2+15 by omega) _ (hx.mul hg)
  have he (x : A₁₉) (hx : twist E₁₉ L₁₉ x = -x) :
      twist E₁₉ L₁₉ (D x) = D x := by
    change twist E₁₉ L₁₉ (extD E₁₉ L₁₉ axis coord x) = _
    rw [twist_extD,hx,map_neg (extD E₁₉ L₁₉ axis coord)]
    exact @neg_neg A₁₉ inferInstance _
  have hmove : (D a*b*c-a*D b*c+a*b*D c)*η =
      (b*c)*(D a*η)- (a*c)*(D b*η) + (a*b)*(D c*η) := by
    rw [(commute_of_twist_fixed E₁₉ L₁₉ (he a ao) b).eq,mul_assoc b,
      (commute_of_twist_fixed E₁₉ L₁₉ (he a ao) c).eq,
      mul_assoc a,(commute_of_twist_fixed E₁₉ L₁₉ (he b bo) c).eq]
    simp only [add_mul]
    have hsub (x y : A₁₉) : (x-y)*η = x*η-y*η := map_sub (LinearMap.mulRight ℝ η) x y
    rw [hsub]
    simp only [mul_assoc]
  rw [top_derivative_raw a b c ao bo co s hEven]
  change evalAt E₁₉ L₁₉ p (_- (_*η)) = _
  rw [hmove]
  simp only [map_sub,map_add,map_mul,hvanish _ hH.1,hvanish _ hH.2.1,hvanish _ hH.2.2,
    mul_zero,sub_zero,add_zero]
  have hp : evalAt E₁₉ L₁₉ p (s.map corrected).prod = 0 := by
    change (evalAt E₁₉ L₁₉ p).toMonoidHom (s.map corrected).prod = 0
    rw [eval_list_prod]
    apply list_prod_zero_from_mem
    obtain ⟨q,hq,hqz⟩ := hPatch
    rw [List.map_map]
    exact List.mem_map.mpr ⟨q,hq,hqz⟩
  rw [hp,sub_zero]

theorem box_obstruction
    (a b c : A₁₉)
    (ao : twist E₁₉ L₁₉ a = -a) (bo : twist E₁₉ L₁₉ b = -b) (co : twist E₁₉ L₁₉ c = -c)
    (s : List (A₁₉×A₁₉)) (hs : s.length=8) (K : Submodule ℝ L₁₉)
    (hDim : Module.finrank ℝ K ≤ 16)
    (hH : ∀ p : E₁₉, AtGrade p K 2 (D a) ∧ AtGrade p K 2 (D b) ∧ AtGrade p K 2 (D c))
    (hEven : ∀ q∈s, IsEvenClosed q.1 ∧ IsEvenClosed (corrected q))
    (hGrade : ∀ (p : E₁₉) q, q∈s → AtGrade p K 2 q.1 ∧ AtGrade p K 1 q.2
      ∧ AtGrade p K 2 (corrected q))
    (hPatch : ∀ p : E₁₉, ∃ q∈s, evalAt E₁₉ L₁₉ p (corrected q)=0)
    (lo hi : E₁₉) (hle : lo≤hi)
    (hFace : ∀ (i : Fin 19) (x : Fin 18 → ℝ),
      x ∈ Set.Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove) →
      scalarFlux (gluedPrimitive a b c s) (Fin.insertNth (α := fun _ => ℝ) i (hi i) x) i =
        scalarFlux (gluedPrimitive a b c s) (Fin.insertNth (α := fun _ => ℝ) i (lo i) x) i)
    (hPos : 0 < ∫ p in Set.Icc lo hi, (scalarTop (a*b*c*(s.map Prod.fst).prod)).val p) :
    False := by
  have he := scalarTop_extD_integral_zero lo hi hle _ hFace
  have hp : (fun p => (scalarTop (D (gluedPrimitive a b c s))).val p) =
      (fun p => (scalarTop (a*b*c*(s.map Prod.fst).prod)).val p) := by
    funext p
    simp only [scalarTop,pairSmooth_eval]
    exact congrArg (evalWedge axis)
      (top_derivative_reduces a b c ao bo co s hs p K hDim (hH p) hEven (hGrade p) (hPatch p))
  have hg : (∫ p in Set.Icc lo hi, (scalarTop (a*b*c*(s.map Prod.fst).prod)).val p) = 0 :=
    (congrArg (fun f : E₁₉→ℝ => ∫ p in Set.Icc lo hi, f p) hp).symm.trans he
  rw [hg] at hPos
  exact (lt_irrefl _ hPos)

end
end PPT.Four.BoxStokes


import PPT.Finite.PhaseInterface
import PPT.BalancedInput

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Closing the two chart bounds against the matrix pressure

Both branches use the same normalized pencil, leading trace phase,
half-plane split and angular measurement. The mixed quadratic expression
is the one per-letter quantity entering the aggregate energy estimate
and the determinant and disk tests.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Roots
open PPT.Bridge.ResolventCount
variable {K : Type} [Field K] [Hermitian K] {n m v : Nat}
variable {Θ : Type} {J : Type w} [Roots R]

omit [Roots R] in
theorem natural_square_eq {i j : Nat} (h : (i:R)^2 = (j:R)^2) : i=j := by
  have hi := PPT.Finite.of_sq (natCast_nonneg (R := R) (a := j))
      (show (i:R)^2 ≤ (j:R)^2 by grind)
  have hj := PPT.Finite.of_sq (natCast_nonneg (R := R) (a := i))
      (show (j:R)^2 ≤ (i:R)^2 by grind)
  by_cases he : i=j
  · exact he
  rcases (show i<j ∨ j<i by omega) with ht|ht
  · have := natCast_lt_natCast_of_lt (R := R) i j ht; grind
  · have := natCast_lt_natCast_of_lt (R := R) j i ht; grind

variable (H : BalancedInput K R Θ n m)

theorem matched_controls (hd : 6 ≤ n)
    (he : ((plusCount H.side:R)-(minusCount H.side:R))^2 = (v:R)^2) :
    ∃ s : Controls R n v, s.β=H.β ∧ s.δ=defect H.coord (H.Y 0) ∧
      s.x=realTrace H.coord (H.Y 0) ∧ s.m=traceBudget (n:R) s.β s.δ := by
  obtain ⟨_,v',_,_,hindex,hctrl⟩ :=
    split_of_diagonalization H.coord H.eigenvalue H.amp H.Y H.ppt H.disk hd H.largest
      H.normalized H.phase H.orientation H.V H.W H.z H.inverse H.leading
  have hv : v=v' := natural_square_eq (he.symm.trans hindex)
  subst v'
  exact hctrl

def mixedWeight (A : List J) (p : J → R) (b : J → Bool) (F G : J → Matrix n K) :=
  PPT.Analytic.total ((List.finRange m).map Fin.succ)
    (fun i => PPT.Inertia.weight H.coord.toReadout H.amp i*payoff H.coord A p b F G (H.Y i))

/-- The determinant input bounds the same mixed expression as the
energy accounting, not an independently chosen proxy. -/
def DeterminantTest (q : R) : Prop :=
  let D := (n:R)
  let δ := defect H.coord (H.Y 0)
  let x := realTrace H.coord (H.Y 0)
  let M := traceBudget D H.β δ
  let t := root H.α
  let r := mixedRadius D (M*M-x*x) δ
  2*q ≤ 2*H.β*price n (majorJ D r (moment H.α t) δ M (root t))

def EnergyTest (v : Nat) (q : R) : Prop :=
  let D := (n:R)
  let δ := defect H.coord (H.Y 0)
  let Z := majorantHead D (count n v) H.β δ
  let g := saving D H.β (root H.α)
  ∃ D' Y W : R,
    H.U ≤ 2+2*H.T+D'-g+2*H.tail+2*Y+W ∧
    D' ≤ Z+PPT.Finite.weight D H.β*(H.T-H.J) ∧
    10*Y ≤ 10*q+17*H.tail ∧
    100*W ≤ 739*H.β^2*(rootMoment H.α)^2

omit [Roots R] in
/-- A zero tail has exactly zero mixed energy. This avoids a positivity
hypothesis on β, or a division by an unverified positive mass. -/
theorem mixed_zero (A : List J) (p : J → R) (b : J → Bool) (F G : J → Matrix n K)
    (h : H.β=0) : mixedWeight H A p b F G=0 := by
  have hm := H.normalized
  rw [List.finRange_succ,PPT.Analytic.total_cons] at hm
  unfold BalancedInput.β at h
  apply total_zero
  intro i hi
  have hn (i : Fin (m+1)) : 0 ≤ PPT.Inertia.weight H.coord.toReadout H.amp i :=
    H.coord.pos _ (Hermitian.cone_norm _)
  have := each_le_total _ (f := PPT.Inertia.weight H.coord.toReadout H.amp)
    (fun j _ => hn j) hi
  have := hn i
  grind


def IndexedEnergy (q : R) : Prop :=
  ∀ v : Nat, v ≤ n → v%2=n%2 →
    ((plusCount H.side:R)-(minusCount H.side:R))^2 = (v:R)^2 → EnergyTest H v q

theorem finite_upper_of_charts (hd : 6 ≤ n) (hc : Complete H.coord)
    (A : List J) (p : J → R) (b : J → Bool) (F G : J → Matrix n K)
    (he : IndexedEnergy H (mixedWeight H A p b F G))
    (hdet : DeterminantTest H (mixedWeight H A p b F G))
    (hdisk : ∀ B, Tail H.coord H.Y B →
      DiskEstimate H.coord (H.Y 0) B (payoff H.coord A p b F G B)) :
    H.FiniteUpper := by
  let q := mixedWeight H A p b F G
  let price₀ := q/H.β
  have heq : H.β*price₀ = q := by
    by_cases hz : H.β=0
    · have hq : q=0 := mixed_zero H A p b F G hz
      grind
    · unfold price₀
      rw [CommSemiring.mul_comm,Field.div_mul_cancel hz]
  intro v hv hpar hi
  obtain ⟨s,hβ,hδ,hx,hm⟩ := matched_controls H hd hi
  obtain ⟨d,y,w,h₁,h₂,h₃,h₄⟩ := he v hv hpar hi
  refine ⟨price₀,⟨d,y,w,h₁,h₂,?_,h₄⟩,?_⟩
  · change 10*y ≤ 10*q+17*H.tail at h₃
    grind
  · have hq : s.β*price₀ ≤ mixedWeight H A p b F G := by rw [hβ,heq]; exact le_refl _
    have hd' :
        let D := (n:R)
        let t := root (1-s.δ)
        let r := mixedRadius D (s.m*s.m-s.x*s.x) s.δ
        2*s.β*price₀ ≤ 2*s.β*price n (majorJ D r (moment (1-s.δ) t) s.δ s.m (root t)) := by
      rw [hm,hβ,hδ,hx,Semiring.mul_assoc (2:R) H.β price₀,heq]
      exact hdet
    have hu := mixed_of_matrix_charts H.coord hc H.eigenvalue H.amp H.Y H.ppt H.disk hd hpar
      H.phase H.normalized s hβ hδ hx hm A p b F G hq hdisk hd'
    rw [hm,hβ,hδ,hx] at hu
    exact hu

/-- Finite-range matrix exclusion from the two energy budgets and
the single-direction disk inequality. The sign index is not supplied. -/
theorem finite_pencil_exclusion (hd : 6 ≤ n) (hd' : n ≤ 31) (hc : Complete H.coord)
    (A : List J) (p : J → R) (b : J → Bool) (F G : J → Matrix n K)
    (he : IndexedEnergy H (mixedWeight H A p b F G))
    (hdet : DeterminantTest H (mixedWeight H A p b F G))
    (hdisk : ∀ B, Tail H.coord H.Y B →
      DiskEstimate H.coord (H.Y 0) B (payoff H.coord A p b F G B)) : False :=
  H.finite_exclusion hd hd' (finite_upper_of_charts H hd hc A p b F G he hdet hdisk)

end Phase

end
end PPT.Finite

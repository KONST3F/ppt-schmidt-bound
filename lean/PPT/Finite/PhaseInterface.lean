import PPT.Finite.PhaseTransfer

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Matrix input to both chart choices

The sole chart inequality supplied is (15) for an arbitrary admissible
disk, with a common signed quadratic energy expressed through tests
B ↦ tr(FB). All rotated test means use the same coefficient family.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace Geometry Roots
variable {K : Type} [Field K] [Hermitian K] {n m v : Nat}
variable {J : Type w} {β H M : R} [Roots R]

def tested (L : Coordinates K R) (Y : Fin (m+1) → Matrix n K)
    (F : J → Matrix n K) (j : J) (i : Fin (m+1)) :=
  read L (center (F j) (Y i))

def payoff (L : Coordinates K R) (A : List J) (p : J → R) (b : J → Bool)
    (F G : J → Matrix n K) (B : Matrix n K) :=
  PPT.Analytic.total A (fun j => p j *
    pair (b j) (read L (center (F j) B)) (read L (center (G j) B)))

omit [Roots R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem observed_payoff (L : Coordinates K R) (Y : Fin (m+1) → Matrix n K)
    (A : List J) (p : J → R) (b : J → Bool) (F G : J → Matrix n K)
    (a : List (C R)) (B : Matrix n K)
    (h : ∀ D, read L (center D B) =
        observation ((List.finRange m).map Fin.succ) a (fun i => read L (center D (Y i)))) :
    energyAt ((List.finRange m).map Fin.succ) A p b (tested L Y F) (tested L Y G) a =
      payoff L A p b F G B := by
  unfold energyAt payoff tested
  apply congrArg (PPT.Analytic.total _)
  funext j
  rw [h,h]

theorem tailT_nn (n : Nat) (β E : R) : 0 ≤ tailT (n:R) β E := by
  unfold tailT
  split
  · exact natCast_nonneg
  · unfold smaller; split
    · exact natCast_nonneg
    · exact nn _

theorem chart_data (L : Coordinates K R) (hc : Complete L) (alg : EigenvalueExists K)
    (Y : Fin (m+1) → Matrix n K) (disk : DiskTest Y) (hd : 6 ≤ n)
    (w : Fin (m+1) → R) (A : List J) (p : J → R) (b : J → Bool) (F G : J → Matrix n K)
    (hmix : β*H ≤ PPT.Analytic.total ((List.finRange m).map Fin.succ)
      (fun i => w i*payoff L A p b F G (Y i)))
    (hest : ∀ B, Tail L Y B → DiskEstimate L (Y 0) B (payoff L A p b F G B)) :
    ChartData n v β (PPT.Inertia.defect L (Y 0)) (L.re (tr (Frame.fin n) (Y 0))) M H
      ((List.finRange m).map Fin.succ) w
      (traceValue L Y) (centerValue L Y) A p b (tested L Y F) (tested L Y G) := by
  refine ⟨hmix,odd_chart_input hc disk alg,?_,?_⟩
  · dsimp only
    intro a ρ ha ha1 hr hm i hi
    have ht := tail_matrix L Y i hi
    exact first_estimate ht disk alg hd ha ha1 hr hm
      (each_center_cap L alg Y disk hd i hi) (hest _ ht)
  · dsimp only
    intro hn _ a k Q ρ ha ha1 hk hQ hr ht hm x hx hx'
    obtain ⟨B,hB,htr,hall⟩ := observed_matrix L hc Y x hx
    have hcenter : read L (center (Y 0) B) =
        observation ((List.finRange m).map Fin.succ) x (centerValue L Y) := hall (Y 0)
    have hK := unit_center_cap L alg Y disk hd x hx
    rw [← htr] at hx'
    rw [← hcenter] at hK
    rw [observed_payoff L Y A p b F G x B hall,← hcenter,← htr]
    exact second_estimate hB disk alg (by omega) ha ha1 hk hQ hr hm ht
      (tailT_nn _ _ _) hx' hK (hest _ hB)


/-- The angular estimate on single matrices and the determinant
bound are separate hypotheses. Neither aggregate disk inequality
nor a special representation of the balanced tail is an input. -/
theorem mixed_of_matrix_charts (L : Coordinates K R) (hc : Complete L)
    (alg : EigenvalueExists K) (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n) (hp : v%2=n%2)
    (hphase : L.im (traceSq (Y 0))=0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (PPT.Inertia.weight L.toReadout a) = 1)
    (s : Controls R n v) (hb : s.β=1-PPT.Inertia.weight L.toReadout a 0)
    (hδ : s.δ=PPT.Inertia.defect L (Y 0)) (hx : s.x=realTrace L (Y 0))
    (hm : s.m=traceBudget (n:R) s.β s.δ)
    (A : List J) (p : J → R) (b : J → Bool) (F G : J → Matrix n K)
    (hmix : s.β*H ≤ PPT.Analytic.total ((List.finRange m).map Fin.succ)
      (fun i => PPT.Inertia.weight L.toReadout a i*payoff L A p b F G (Y i)))
    (hest : ∀ B, Tail L Y B → DiskEstimate L (Y 0) B (payoff L A p b F G B))
    (hdet : let D := (n:R)
            let t := root (1-s.δ)
            let r := mixedRadius D (s.m*s.m-s.x*s.x) s.δ
            2*s.β*H ≤ 2*s.β*price n (majorJ D r (moment (1-s.δ) t) s.δ s.m (root t))) :
    MixedEstimates n v s.β s.δ s.x s.m H := by
  have hh := chart_data (v := v) (M := s.m) L hc alg Y disk hd
      (PPT.Inertia.weight L.toReadout a) A p b F G hmix hest
  rw [← hδ] at hh
  obtain ⟨h₁,h₂⟩ := matrix_letters L alg a Y ppt disk hd hp hphase hs s hb hδ hx hm hh
  exact estimates_of_letters s hd hp hdet h₁ h₂

end Phase

end
end PPT.Finite

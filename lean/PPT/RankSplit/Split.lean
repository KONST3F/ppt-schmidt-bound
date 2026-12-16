import PPT.RankSplit.Direction
import PPT.RankSplit.Line

/-! Simultaneous PPT rank reduction along a trace-zero direction. The final
statement supplies honest PPT endpoint matrices with strictly smaller birank
sums, not just a local perturbation. -/
namespace PPT.RankSplit
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

noncomputable section

abbrev IsPhysicalPPT {A B : Type} (R : CMat (A × B)) : Prop :=
  R.PosSemidef ∧ (pt R).PosSemidef

def biRank {A B : Type} [Fintype A] [Fintype B] (R : CMat (A × B)) : Nat := R.rank+(pt R).rank

theorem not_pd_rank_lt {r : Nat} {S : CMat (Fin r)} (hs : S.PosSemidef) (hn : ¬ S.PosDef) : S.rank < r := by
  have hn' := mt hs.isHermitian.posDef_iff_eigenvalues_pos.mpr hn
  push Not at hn'
  obtain ⟨i,hi⟩ := hn'
  have he : hs.isHermitian.eigenvalues i=0 := le_antisymm hi (hs.eigenvalues_nonneg i)
  rw [hs.isHermitian.rank_eq_card_non_zero_eigs]
  exact (Fintype.card_subtype_lt (p := fun j : Fin r => hs.isHermitian.eigenvalues j ≠ 0) (x := i) (not_not_intro he)).trans_eq (Fintype.card_fin r)

theorem support_trace {N : Type} [Fintype N] {r : Nat} {E : Matrix N (Fin r) ℂ}
    (hE : Eᴴ*E=1) (X : CMat (Fin r)) : (supportEmbed E X).trace = X.trace := by
  rw [supportEmbed, Matrix.trace_mul_comm,← Matrix.mul_assoc,hE,one_mul]

theorem support_line {N : Type} [Fintype N] {r : Nat} (E : Matrix N (Fin r) ℂ)
    (D X : CMat (Fin r)) (t : ℝ) :
    supportEmbed E (onLine D X t) = supportEmbed E D+t • supportEmbed E X := by
  simp [supportEmbed,onLine,Matrix.mul_add,Matrix.add_mul]

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "N" => A × B

set_option maxHeartbeats 950000 in
theorem ppt_high_birank_split (R : CMat N) (hR : IsPhysicalPPT R)
    (hd : (Fintype.card N)^2 + 1 < R.rank^2+(pt R).rank^2) :
    ∃ (l u : CMat N) (w : ℝ),
      0≤w ∧ w≤1 ∧ IsPhysicalPPT l ∧ IsPhysicalPPT u ∧
      biRank l < biRank R ∧ biRank u < biRank R ∧
      l.trace=R.trace ∧ u.trace=R.trace ∧ R=w • l+(1-w) • u := by
  classical
  obtain ⟨E,D,hE,hD,eR⟩ := psd_has_support R hR.1
  obtain ⟨F,S,hF,hS,eΓ⟩ := psd_has_support (pt R) hR.2
  obtain ⟨X,Y,xn,xy,zt⟩ := rank_split_perturbations hE hF hd
  have hz : X.val.trace=0 := (support_trace hE _).symm.trans zt
  have nX : X.val≠0 := by
    intro H
    apply xn
    rw [H,supportEmbed,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨a,b,ha,hb,hPa,hPb,hQa,hQb⟩ := supported_line_endpoints hD hS X.property Y.property hz nX
  let K := supportEmbed E X.val
  let m := fun t : ℝ => R+t • K
  have o (t : ℝ) : m t=supportEmbed E (onLine D X.val t) := by
    rw [support_line]
    exact congrArg (fun M : CMat N => M+t • K) eR
  have oΓ (t : ℝ) : pt (m t)=supportEmbed F (onLine S Y.val t) := by
    rw [support_line]
    calc
      pt (m t) = pt R + t • pt K := rfl
      _ = supportEmbed F S+t • supportEmbed F Y.val := congrArg₂ (fun W Z : CMat N => W+t • Z) eΓ xy
  have pos (t : ℝ) (hp : validLine D X.val S Y.val t) : IsPhysicalPPT (m t) := by
    refine ⟨?_,?_⟩
    · rw [o]; exact (support_psd hE _).mpr hp.1
    · rw [oΓ]; exact (support_psd hF _).mpr hp.2
  have rankEq (t : ℝ) : biRank (m t) = (onLine D X.val t).rank+(onLine S Y.val t).rank := by
    have g : (m t).rank = (onLine D X.val t).rank := (congrArg Matrix.rank (o t)).trans (support_rank hE _)
    have f : (pt (m t)).rank=(onLine S Y.val t).rank := (congrArg Matrix.rank (oΓ t)).trans (support_rank hF _)
    exact congrArg₂ Nat.add g f
  have drop (t : ℝ) (p : validLine D X.val S Y.val t) (hn : ¬strictLine D X.val S Y.val t) :
      biRank (m t)<biRank R := by
    rw [rankEq]
    have p₁ : (onLine D X.val t).rank ≤ R.rank :=
      (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)
    have p₂ : (onLine S Y.val t).rank ≤ (pt R).rank :=
      (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)
    change (onLine D X.val t).rank+(onLine S Y.val t).rank<R.rank+(pt R).rank
    have e : ¬(onLine D X.val t).PosDef ∨ ¬(onLine S Y.val t).PosDef := not_and_or.mp hn
    rcases e with f|f
    · exact Nat.add_lt_add_of_lt_of_le (not_pd_rank_lt p.1 f) p₂
    · exact Nat.add_lt_add_of_le_of_lt p₁ (not_pd_rank_lt p.2 f)
  have tr (t : ℝ) : (m t).trace=R.trace := by simp [m,Matrix.trace_add,Matrix.trace_smul,K,zt]
  let w := b/(b-a)
  have posD : 0 < b-a := by linarith
  have hw : 0 ≤ w := div_nonneg hb.le posD.le
  have hW : w≤1 := (div_le_iff₀ posD).mpr (by linarith)
  refine ⟨m a,m b,w,hw,hW,pos a hPa,pos b hPb,drop a hPa hQa,drop b hPb hQb,tr a,tr b,?_⟩
  have fold : w*a+(1-w)*b=0 := by
    unfold w
    field_simp [posD.ne']
    ring
  ext i j
  change R i j = (w:ℂ)*(R i j+(a:ℂ)*K i j)+((1-w:ℝ):ℂ)*(R i j+(b:ℂ)*K i j)
  have eq : (w:ℂ)*(a:ℂ)+(1-(w:ℂ))*(b:ℂ)=0 := by exact_mod_cast fold
  rw [Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -(K i j)*eq

end
end PPT.RankSplit

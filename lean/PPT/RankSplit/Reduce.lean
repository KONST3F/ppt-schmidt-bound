import PPT.RankSplit.Split

/-! Finite induction reduces any convex PPT predicate to the extremal birank
regime. For a qubit and a qutrit laboratory the remaining biranks are explicit. -/
namespace PPT.RankSplit
open Matrix
open scoped ComplexOrder

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "N" => A × B

theorem reduce_birank (P : CMat N → Prop)
    (combine : ∀ L R : CMat N, ∀ w : ℝ, 0≤w → w≤1 → P L → P R → P (w • L+(1-w) • R))
    (small : ∀ R : CMat N, IsPhysicalPPT R →
       R.rank^2+(pt R).rank^2≤(Fintype.card N)^2+1 → P R)
    (R : CMat N) (hR : IsPhysicalPPT R) : P R := by
  have run (k : ℕ) : ∀ R : CMat N, biRank R=k → IsPhysicalPPT R → P R := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro M rankK ppt
      by_cases h : M.rank^2+(pt M).rank^2≤(Fintype.card N)^2+1
      · exact small M ppt h
      · obtain ⟨L,R,w,hwl,hwu,hL,hR,rankL,rankR,_,_,eq⟩ :=
          ppt_high_birank_split M ppt (lt_of_not_ge h)
        rw [rankK] at rankL rankR
        rw [eq]
        exact combine L R w hwl hwu (ih _ rankL _ rfl hL) (ih _ rankR _ rfl hR)
  exact run _ R rfl hR

theorem classify_low_birank_2x3 {r s : Nat} (h : r^2+s^2≤37) :
    r≤3 ∨ s≤3 ∨ (r=4 ∧ s=4) := by
  by_cases a : r≤3
  · exact Or.inl a
  by_cases b : s≤3
  · exact Or.inr (Or.inl b)
  right
  have gp (x y : Nat) (he : x≤y) : x^2≤y^2 := Nat.pow_le_pow_left he 2
  have e₁ : r≤4 := by
    by_contra! h5
    have g₁ := gp 5 r (by omega)
    have g₂ := gp 4 s (by omega)
    norm_num at g₁ g₂
    omega
  have e₂ : s≤4 := by
    by_contra! h5
    have g₁ := gp 4 r (by omega)
    have g₂ := gp 5 s (by omega)
    norm_num at g₁ g₂
    omega
  omega

theorem reduce_two_by_three (P : CMat N → Prop) (hA : Fintype.card A=2) (hB : Fintype.card B=3)
    (combine : ∀ L R : CMat N, ∀ w : ℝ, 0≤w → w≤1 → P L → P R → P (w • L+(1-w) • R))
    (low : ∀ R : CMat N, IsPhysicalPPT R → (R.rank≤3 ∨ (pt R).rank≤3) → P R)
    (middle : ∀ R : CMat N, IsPhysicalPPT R → R.rank=4 → (pt R).rank=4 → P R)
    (R : CMat N) (hR : IsPhysicalPPT R) : P R := by
  refine reduce_birank P combine ?_ R hR
  intro M hp ht
  have H : M.rank^2+(pt M).rank^2≤37 := by simpa [Fintype.card_prod,hA,hB] using ht
  rcases classify_low_birank_2x3 H with h|h|⟨h,h'⟩
  · exact low M hp (Or.inl h)
  · exact low M hp (Or.inr h)
  · exact middle M hp h h'

end
end PPT.RankSplit

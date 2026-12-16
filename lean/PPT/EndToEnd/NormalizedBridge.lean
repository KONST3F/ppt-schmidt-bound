import PPT.EndToEnd.Coverage
import PPT.Concrete.Homogeneous

/-!
A concrete arbitrary-state to normalized-pencil contradiction reduction.
This is a glue lemma, not an assertion that normalized pencils are impossible.
-/
namespace PPT.EndToEnd

open scoped ComplexOrder BigOperators ComplexConjugate

theorem region_from_normalized_contradiction {d : Nat} (hd : 2 ≤ d)
    (impossible : PPT.Concrete.NormalizedPencil d → False) : Goal ℂ d := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, d = n+1 := ⟨d-1, by omega⟩
  intro ρ hp
  by_contra hn
  obtain ⟨hρ,hΓ⟩ := (PPT.Concrete.ppt_iff_posSemidef ρ).mp hp
  obtain ⟨P⟩ := PPT.Concrete.normalize_counterexample (by omega) ρ hρ hΓ (by simpa using hn)
  exact impossible P

end PPT.EndToEnd

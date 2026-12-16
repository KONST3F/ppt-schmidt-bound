
import PPT.Concrete.FiniteCirclePrice
import PPT.Concrete.NormalizedMixed

/-! The finite-dimensional normalized complex pencil is impossible. -/
namespace PPT.Concrete

open PPT.Finite PPT.Inertia
noncomputable section

variable {n : Nat}
namespace NormalizedPencil

theorem finite_pair_score (P : NormalizedPencil n) (hd : 6≤n) (i : Fin (P.m+1)) :
    P.nativePairScore hd i ≤ P.nativeMixedPrice hd := by
  apply P.pair_score_from_circle hd i
  have h := P.averaged_mixed_pair hd i
  have hn : (2:ℝ)<n := by
    have hh : (6:ℝ)≤n := by exact_mod_cast hd
    linarith
  have hu := mul_le_mul_of_nonneg_left h (sq_nonneg ((n:ℝ)-2))
  have hcancel (X : ℝ) :
      ((n:ℝ)-2)^2*((1/((n:ℝ)-2))^2*X)=X := by field_simp [sub_ne_zero.mpr hn.ne']
  have hM : 0≤rootMoment (P.balanced hd).α := (rootMoment_spec (P.alpha_pos hd)).1
  have he (x y : ℝ) : 1/((n:ℝ)-2)*x*y=x*y/((n:ℝ)-2) := by ring
  dsimp only at hu ⊢
  rw [hcancel,he] at hu
  rw [Real.sqrt_sq hM]
  exact hu

theorem no_finite (P : NormalizedPencil n) (hd : 6≤n) (hd' : n≤31) : False :=
  P.finite_from_mixed_pairs hd hd' (fun i=>P.finite_pair_score hd i.succ)

end NormalizedPencil
end
end PPT.Concrete


import PPT.Concrete.Stable
import PPT.Concrete.Dual
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Finset.Max

/-! Finite enumeration and coefficient identities for a normalized pencil. -/
namespace PPT.Concrete

open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {m n : Nat}

theorem finite_head_index [Nontrivial I] (p : I → ℝ) (i₀ : I) :
    ∃ (m : Nat) (e : Option (Fin (m+1)) ≃ I),
      e none = i₀ ∧ ∀ j, p (e (some j)) ≤ p (e (some 0)) := by
  let J := {i : I // i ≠ i₀}
  obtain ⟨i,hi⟩ := exists_ne i₀
  have _ : Nonempty J := ⟨⟨i,hi⟩⟩
  have hn : Fintype.card J ≠ 0 := (Fintype.card_pos (α := J)).ne'
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let g : Fin (m+1) ≃ J := (Fintype.equivOfCardEq ((Fintype.card_fin _).trans hm.symm))
  obtain ⟨jm,_,hmx⟩ := Finset.exists_max_image (Finset.univ : Finset J) (fun j => p j.1) Finset.univ_nonempty
  let g' := (Equiv.swap 0 (g.symm jm)).trans g
  let e := (Equiv.optionCongr g').trans (Equiv.optionSubtypeNe i₀)
  have hg : g' 0 = jm := by simp [g']
  refine ⟨m,e,?_ ,fun j => ?_⟩
  · change Equiv.optionSubtypeNe i₀ none = i₀
    exact Equiv.optionSubtypeNe_none i₀
  · have hh := hmx (g' j) (Finset.mem_univ _)
    change p (g' j).val ≤ p (g' 0).val
    rw [hg]
    exact hh

theorem real_total_fin (f : Fin n → ℝ) :
    PPT.Analytic.total (List.finRange n) f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, PPT.Analytic.total_cons, Fin.sum_univ_succ]
    have hmap (L : List (Fin n)) :
        PPT.Analytic.total (L.map Fin.succ) f = PPT.Analytic.total L (fun i => f i.succ) := by
      induction L with
      | nil => rfl
      | cons j L ih => simp only [List.map_cons, PPT.Analytic.total_cons, ih]
    rw [hmap, ih]

theorem total_option_fin (f : Option (Fin n) → ℂ) :
    PPT.total (PPT.Frame.fin n).opt.items f = ∑ i, f i := by
  rw [Fintype.sum_option]
  change f none + PPT.total ((List.finRange n).map some) f = _
  have hmap (L : List (Fin n)) :
      PPT.total (L.map some) f = PPT.total L (fun i => f (some i)) := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      change f (some j) + PPT.total (L.map some) f =
        f (some j) + PPT.total L (fun i => f (some i))
      rw [ih]
  rw [hmap, total_fin]

def assembledDensity (a : Fin m → ℂ) (Y : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (PairDim n) (PairDim n) ℂ :=
  PPT.Trace.density (PPT.Frame.fin m).opt.items
    (PPT.Singular.attach (PPT.Singular.eye n ℂ) (fun i => PPT.Inertia.smul (a i) (Y i)))

theorem assembledDensity_eq (a : Fin m → ℂ) (Y : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    assembledDensity a Y = ketProjector (fun p : PairDim n => (1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) +
      ∑ i, ketProjector (fun p : PairDim n => (a i • Y i) p.1 p.2) := by
  ext i j
  unfold assembledDensity PPT.Trace.density
  rw [total_option_fin, Fintype.sum_option]
  simp only [PPT.Singular.attach, Option.elim, Matrix.add_apply, Matrix.sum_apply, eye_fin,
    PPT.Inertia.smul, ketProjector, bar_complex]
  rfl

theorem assembledDensity_hermitian (a : Fin m → ℂ) (Y : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    (assembledDensity a Y).IsHermitian := by
  rw [assembledDensity_eq]
  change (_ + _)ᴴ = _
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, (ketProjector_isHermitian _).eq]

theorem partialTranspose_hermitian {ρ : Matrix (PairDim n) (PairDim n) ℂ}
    (h : ρ.IsHermitian) : (partialTranspose ρ).IsHermitian := by
  unfold Matrix.IsHermitian at h ⊢
  ext i j
  change star (ρ (i.1,j.2) (j.1,i.2)) = ρ (j.1,i.2) (i.1,j.2)
  exact congrFun (congrFun h _) _

theorem assembledDensity_continuous (a : Fin m → ℂ) :
    Continuous (assembledDensity (n := n) a) := by
  change Continuous (fun Y : Fin m → Matrix (Fin n) (Fin n) ℂ => assembledDensity a Y)
  simp_rw [assembledDensity_eq]
  apply continuous_const.add (continuous_finsetSum _ fun i _ => ketProjector_continuous.comp ?_)
  fun_prop

theorem partialTranspose_continuous :
    Continuous (partialTranspose : Matrix (PairDim n) (PairDim n) ℂ → Matrix (PairDim n) (PairDim n) ℂ) := by
  unfold partialTranspose
  fun_prop

end
end PPT.Concrete


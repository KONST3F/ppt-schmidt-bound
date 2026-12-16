import PPT.Concrete.Scalars
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Finite complex ensembles and the standard matrix interfaces

This module spells out the conversions from the abstract Gram/List
representation to ordinary finite matrix arithmetic. Repeated list entries
are handled by taking one column per occurrence, not by treating the frame
as a finite set.
-/

namespace PPT.Concrete

open scoped ComplexConjugate BigOperators
open Matrix

noncomputable section

variable {A B I J : Type} {n r : Nat}

theorem sigma_sum (f : Fin n → ℂ) : PPT.sigma f = ∑ i, f i := by
  induction n with
  | zero => simp [PPT.sigma]
  | succ n ih => rw [PPT.sigma, Fin.sum_univ_succ, ih]

theorem ip_occurrences (l : List I) (x y : I → ℂ) :
    PPT.ip l x y = ∑ p : Fin l.length, x (l.get p) * star (y (l.get p)) := by
  induction l with
  | nil => simp [PPT.ip]
  | cons i l ih =>
    change PPT.ip (i :: l) x y = ∑ p : Fin (l.length+1), x ((i :: l).get p) * star (y ((i :: l).get p))
    rw [Fin.sum_univ_succ]
    change x i * star (y i) + PPT.ip l x y = x i * star (y i) + ∑ p : Fin l.length, x (l.get p) * star (y (l.get p))
    rw [ih]

def frameOfFintype (I : Type) [Fintype I] : PPT.Frame I where
  items := (List.finRange (Fintype.card I)).map (Fintype.equivFin I).symm
  covers i := List.mem_map.mpr ⟨Fintype.equivFin I i, List.mem_finRange _,
    Equiv.symm_apply_apply _ _⟩

theorem ip_fin (x y : Fin n → ℂ) :
    PPT.ip (List.finRange n) x y = ∑ i, x i * star (y i) := by
  induction n with
  | zero => simp [PPT.ip]
  | succ n ih =>
    rw [List.finRange_succ, PPT.ip, List.foldr_cons, Fin.sum_univ_succ]
    change x 0 * star (y 0) + PPT.ip ((List.finRange n).map Fin.succ) x y = _
    rw [PPT.ip_map, ih]

theorem ip_fintype [Fintype I] (x y : I → ℂ) :
    PPT.ip (frameOfFintype I).items x y = ∑ i, x i * star (y i) := by
  unfold frameOfFintype
  rw [PPT.ip_map, ip_fin]
  exact Equiv.sum_comp (Fintype.equivFin I).symm (fun i => x i * star (y i))

/-- Partial transpose on the first tensor factor. -/
def partialTranspose (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => ρ (j.1, i.2) (i.1, j.2)

theorem partialTranspose_eq_gamma (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTranspose ρ = PPT.gamma ρ := rfl

/-- Finite ensemble of complex vectors with Schmidt rank at most r. -/
abbrev SchmidtNumberLE (r : Nat) (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  PPT.SchmidtLE r ρ

theorem gram_explicit (F : PPT.Frame I) (X : A × B → I → ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) (hX : ∀ i j, PPT.ip F.items (X i) (X j) = ρ i j) :
    ∃ G : Matrix (A × B) (Fin F.items.length) ℂ, G * Gᴴ = ρ := by
  let G : Matrix (A × B) (Fin F.items.length) ℂ := fun i t => X i (F.items.get t)
  refine ⟨G, ?_⟩
  ext i j
  rw [← hX i j, ip_occurrences, Matrix.mul_apply]
  rfl

/-- Coefficient matrix of a vector with bipartite coordinates. -/
def coefficients (x : A × B → ℂ) : Matrix A B ℂ :=
  fun i j => x (i,j)

theorem rankLE_iff_factor (x : A × B → ℂ) :
    PPT.RankLE r x ↔ ∃ (L : Matrix A (Fin r) ℂ) (R : Matrix (Fin r) B ℂ),
      coefficients x = L * R := by
  constructor
  · intro ⟨a, b, h⟩
    refine ⟨fun i t => a t i, b, ?_⟩
    ext i j
    change x (i,j) = ∑ t : Fin r, a t i * b t j
    rw [← sigma_sum]
    exact h i j
  · intro ⟨L, R, h⟩
    refine ⟨fun t i => L i t, R, ?_⟩
    intro i j
    rw [sigma_sum]
    exact congrFun (congrFun h i) j


end
end PPT.Concrete


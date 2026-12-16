import PPT.Linear
import Init.Grind.FieldNormNum
import Init.GrindInstances.Ring.Rat

/-!
Entries and pivots can be computed and checked over exact rationals. A
positive pivot gives a finite Gram factor over any characteristic-zero
Hermitian field. We construct a sum of squares of rational entries
instead of assuming the field has positive square roots.
-/

namespace PPT.Rational
open Lean.Grind
open Lean.Grind.Field.NormNum
open PPT.Trace PPT.Singular

attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K]
variable {A B I J : Type}

abbrev cast (p : Rat) : K := ofRat p

theorem cast_nat (n : Nat) : cast (n : Rat) = (n : K) := (natCast_eq n).symm
theorem cast_int (n : Int) : cast (n : Rat) = (n : K) := (intCast_eq n).symm
theorem cast_zero : cast (0 : Rat) = (0 : K) := (ofNat_eq 0).symm
theorem cast_one : cast (1 : Rat) = (1 : K) := (ofNat_eq 1).symm

theorem bar_nat [Hermitian K] (n : Nat) : bar (n : K) = (n : K) := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Hermitian.bar_zero]
  | succ n ih =>
    rw [Semiring.natCast_succ,Hermitian.bar_add,ih,Hermitian.bar_one]

theorem bar_neg [Hermitian K] (x : K) : bar (-x) = -bar x := by
  have h : (0:K) - x = -x := by grind
  rw [← h,bar_sub,Hermitian.bar_zero]
  grind

theorem bar_int [Hermitian K] (n : Int) : bar (n : K) = (n : K) := by
  cases n
  next n => rw [Int.ofNat_eq_natCast,Ring.intCast_natCast,bar_nat]
  next n =>
    rw [Int.negSucc_eq,Ring.intCast_neg,Ring.intCast_add,Ring.intCast_natCast,Ring.intCast_one,
      bar_neg,Hermitian.bar_add,bar_nat,Hermitian.bar_one]

theorem bar_inv [Hermitian K] (x : K) : bar x⁻¹ = (bar x)⁻¹ := by
  by_cases h : x=0
  · rw [h, Field.inv_zero,Hermitian.bar_zero,Field.inv_zero]
  · have hh := congrArg bar (Field.mul_inv_cancel h)
    rw [Hermitian.bar_mul,Hermitian.bar_one] at hh
    have := bar_ne h
    grind

theorem bar_div [Hermitian K] (x y : K) : bar (x / y) = (bar x)/(bar y) := by
  simp only [Field.div_eq_mul_inv,Hermitian.bar_mul,bar_inv]

theorem bar_cast [Hermitian K] (w : Rat) : bar (cast w : K) = cast w := by
  unfold cast ofRat
  rw [bar_div,bar_nat,bar_int]

theorem cast_ne_zero (w : Rat) [IsCharP K 0] (h : w ≠ 0) : (cast w : K) ≠ 0 := by
  have H := congrArg (cast (K:=K)) (Field.mul_inv_cancel h)
  change (ofRat (w*w⁻¹) : K) = cast 1 at H
  rw [ofRat_mul,cast_one] at H
  intro z
  change (ofRat w : K) = 0 at z
  rw [z,Semiring.zero_mul] at H
  exact Field.zero_ne_one H

theorem total_cast [IsCharP K 0] (l : List I) (f : I → Rat) :
    cast (total l f) = total l (fun i => (cast (f i) : K)) := by
  induction l with
  | nil => exact cast_zero
  | cons i l ih =>
    change cast (f i + total l f) = cast (f i) + total l (fun i => (cast (f i) : K))
    simp only [cast,ofRat_add,ih]

theorem sigma_cast [IsCharP K 0] {n : Nat} (f : Fin n → Rat) :
    cast (sigma f) = sigma (fun i => (cast (f i) : K)) := by
  simp only [sigma_total,total_cast]

variable [Hermitian K]

theorem ip_stretch (s : List I) (x y : I → K) (a b : K) :
    ip s (fun i => a*x i) (fun i => b*y i) = a * bar b * ip s x y := by
  induction s with
  | nil => change 0 = a * bar b * 0; grind
  | cons i s ih =>
    change a*x i * bar (b*y i) + ip s (fun i => a*x i) (fun i => b*y i) =
      a*bar b*(x i * bar (y i) + ip s x y)
    rw [Hermitian.bar_mul,ih]
    grind

theorem ip_constant (s : List I) (x y : K) :
    ip s (fun _ => x) (fun _ => y) = (s.length : K) * x * bar y := by
  induction s with
  | nil => change 0 = (↑(0:Nat):K)*x*bar y; grind
  | cons i s ih =>
    change x * bar y + ip s (fun _ => x) (fun _ => y) = (↑(s.length+1):K)*x*bar y
    rw [ih,Semiring.natCast_succ]
    grind

/-- Write a nonnegative rational as a Gram square without irrational
entries. If w = m/d, take md copies of the entry 1/d. -/
theorem norm_ofRat [IsCharP K 0] (w : Rat) (hw : 0 ≤ w) :
    ∃ (I : Type) (F : Frame I) (u : I → K), ip F.items u u = cast w := by
  let m := w.num.toNat
  let n := m*w.den
  let k := (w.den : K)⁻¹
  have hh : 0 ≤ w.num := by exact Rat.num_nonneg.mpr hw
  have hm : (m:Int) = w.num := Int.toNat_of_nonneg hh
  have hd := Field.natCast_ne_zero (α:=K) w.den_nz
  refine ⟨Fin n,Frame.fin n,fun _ => k,?_⟩
  rw [ip_constant]
  have len : (Frame.fin n).items.length=n := List.length_finRange
  rw [len]
  unfold cast ofRat n k
  rw [bar_inv,bar_nat,Semiring.natCast_mul,← hm,Ring.intCast_natCast]
  grind

/-- Gram form for matrices indexed by a single set. -/
def HasGram (M : Mat A K) : Prop :=
  ∃ (I : Type) (F : Frame I) (X : A → I → K), ∀ i j, ip F.items (X i) (X j) = M i j

theorem gram_zero : HasGram (fun (_ _ : A) => (0 : K)) :=
  ⟨Fin 0,Frame.fin 0,fun _ _ => 0,fun _ _ => rfl⟩

theorem gram_add {A₀ B₀ : Mat A K} (ha : HasGram A₀) (hb : HasGram B₀) :
    HasGram (fun i j => A₀ i j + B₀ i j) := by
  obtain ⟨I,F,X,hX⟩ := ha
  obtain ⟨J,G,Y,hY⟩ := hb
  refine ⟨Sum I J,F.sum G,fun i => Sum.elim (X i) (Y i),?_⟩
  intro i j
  rw [ip_sum]
  simp only [Sum.elim_inl,Sum.elim_inr,hX,hY]

theorem gram_reindex {M : Mat A K} (p : B → A) (h : HasGram M) :
    HasGram (fun i j => M (p i) (p j)) := by
  obtain ⟨I,F,X,hX⟩ := h
  exact ⟨I,F,fun i => X (p i),fun i j => hX (p i) (p j)⟩

theorem gram_outer [IsCharP K 0] (w : Rat) (hw : 0 ≤ w) (v : A → K) :
    HasGram (fun i j => cast w * v i * bar (v j)) := by
  obtain ⟨I,F,u,hu⟩ := norm_ofRat (K:=K) w hw
  refine ⟨I,F,fun i s => v i*u s,?_⟩
  intro i j
  rw [ip_stretch,hu]
  grind

/-- Adjoining a zero row and column in front preserves a Gram factor. -/
def pad {n : Nat} (N : Mat (Fin n) K) (i j : Fin (n+1)) : K :=
  Fin.cases (0 : K) (fun s => Fin.cases (0 : K) (N s) j) i

theorem gram_pad {n : Nat} {N : Mat (Fin n) K} (h : HasGram N) :
    HasGram (pad N) := by
  obtain ⟨I,F,X,hX⟩ := h
  refine ⟨I,F,(fun i => Fin.cases (fun _ => (0 : K)) X i),?_⟩
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact ip_zero_left _ _
  · exact ip_zero_left _ _
  · exact ip_zero_right _ _
  · exact hX _ _

/-- Rational matrix -> matrix over a characteristic-zero field. -/
def map (M : A → B → Rat) : A → B → K := fun i j => cast (M i j)

theorem ip_prod (F : Frame I) (G : Frame J) (u v : I → K) (x y : J → K) :
    ip (F.prod G).items (fun p => u p.1*x p.2) (fun p => v p.1*y p.2) =
     ip F.items u v * ip G.items x y := by
  have r (s : List I) :
      ip (s.flatMap (fun i => G.items.map (fun j => (i,j))))
        (fun p => u p.1*x p.2) (fun p => v p.1*y p.2) =
      ip s u v * ip G.items x y := by
    induction s with
    | nil => change 0 = 0 * ip G.items x y; grind
    | cons i s ih =>
      rw [List.flatMap_cons,ip_append,ip_map,ih]
      change ip G.items (fun t => u i*x t) (fun t => v i*y t) + ip s u v*ip G.items x y = _
      rw [ip_stretch]
      change u i*bar (v i)*ip G.items x y + ip s u v*ip G.items x y =
        (u i*bar (v i)+ip s u v)*ip G.items x y
      grind
  exact r F.items

/-- Positive rational scale of a Gram factor, preserving the rank of
each column up to multiplication by a scalar. -/
theorem gram_scale [IsCharP K 0] (w : Rat) (hw : 0 ≤ w) {M : Mat A K}
    (hM : HasGram M) : HasGram (fun i j => cast w * M i j) := by
  obtain ⟨I,F,u,hu⟩ := norm_ofRat (K:=K) w hw
  obtain ⟨J,G,X,hX⟩ := hM
  refine ⟨I × J,F.prod G,fun i p => u p.1*X i p.2,?_⟩
  intro i j
  rw [ip_prod,hu,hX]

omit [Hermitian K] in
theorem rank_scale {n : Nat} (r : K) {X : A × B → K} (hX : RankLE n X) :
    RankLE n (fun p => r*X p) := by
  obtain ⟨a,b,ab⟩ := hX
  refine ⟨fun j i => r*a j i,b,?_⟩
  intro i j
  simp only [ab,Semiring.mul_assoc,sigma_left]

theorem schmidt_scale [IsCharP K 0] {n : Nat} (w : Rat) (hw : 0 ≤ w)
    {M : State A B K} (hM : SchmidtLE n M) :
    SchmidtLE n (fun i j => cast w * M i j) := by
  obtain ⟨I,F,u,hu⟩ := norm_ofRat (K:=K) w hw
  obtain ⟨J,G,X,hX,hR⟩ := hM
  refine ⟨I × J,F.prod G,fun i p => u p.1*X i p.2,?_,?_⟩
  · intro i j
    rw [ip_prod,hu,hX]
  · intro p
    exact rank_scale (u p.1) (hR p.2)
end PPT.Rational

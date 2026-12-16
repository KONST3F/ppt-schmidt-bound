import PPT.Polarization
import PPT.Analytic.Pencil

/-!
# Real scalar readout for the trace pencil

The interface records only elementary rules of the real-part map.
No matrix inequality is assumed. The real trace bound and the normalized
row-contraction array are obtained from the field-level lemmas.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I : Type} {n m : Nat}

structure Readout (K : Type) (R : Type u) [Field K] [Hermitian K] [CommRing R] [LE R] where
  re : K → R
  zero : re 0 = 0
  one : re 1 = 1
  add : ∀ x y, re (x+y) = re x + re y
  real_mul : ∀ x y, bar x = x → re (x*y) = re x * re y
  pos : ∀ x, Hermitian.cone x → 0 ≤ re x

namespace Readout
variable (L : Readout K R)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sub (x y : K) : L.re (x-y) = L.re x - L.re y := by
  have t := L.add (x-y) y
  rw [show x-y+y=x by grind] at t
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem natural (k : Nat) : L.re (k:K) = (k:R) := by
  induction k with
  | zero => rw [Semiring.natCast_zero,Semiring.natCast_zero,L.zero]
  | succ k ih => rw [Semiring.natCast_succ,Semiring.natCast_succ,L.add,ih,L.one]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_real (s : List I) (f : I → K) :
    L.re (total s f) = PPT.Analytic.total s (fun i => L.re (f i)) := by
  induction s with
  | nil => exact L.zero
  | cons i s ih =>
    change L.re (f i + total s f) = L.re (f i) + PPT.Analytic.total s (fun i => L.re (f i))
    rw [L.add,ih]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem two : L.re 2 = 2 := by
  rw [show (2:K)=1+1 by grind,L.add,L.one]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem four : L.re 4 = 4 := by
  rw [show (4:K)=2+2 by grind,L.add,L.two]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sq_product (x y : K) : L.re (sq (x*y)) = L.re (sq x) * L.re (sq y) := by
  rw [sq_mul,L.real_mul _ _ (Squares.norm x).real]

end Readout

def rows (L : Readout K R) (x : R) (Y : Fin m → Matrix n K) (i j : Fin m) :=
  x^2 * L.re (sq (traceRow Y i j))

theorem normalized_rows (L : Readout K R) (alg : EigenvalueExists K)
    (Y : Fin m → Matrix n K) (h : DiskTest Y) {x : R} (hx : (n:R)*x = 1) (hp : 0 < x) :
    PPT.Analytic.RowData (List.finRange m) (rows L x Y) := by
  refine ⟨?_,?_,?_⟩
  · intro i _ j _
    exact mul_nonneg sq_nonneg (L.pos _ (Hermitian.cone_norm _))
  · intro i _ j _
    unfold rows
    rw [traceRow_symm Y i j]
  · intro i _
    have t := L.pos _ (row_contraction alg Y h i)
    have h4 : bar (4:K) = 4 := by
      rw [show (4:K)=(1+1)+(1+1) by grind]
      simp only [Hermitian.bar_add,Hermitian.bar_one]
    have hn := (Squares.natural (K := K) n).real
    rw [Semiring.mul_assoc,L.real_mul _ _ h4,L.real_mul _ _ hn,L.sub,
      L.real_mul _ _ hn,L.four,L.natural,L.total_real] at t
    have := mul_le_mul_of_nonneg_right t (mul_nonneg (show 0 ≤ x by grind) (sq_nonneg (a := x)))
    unfold rows
    rw [PPT.Analytic.total_scale]
    have := congrArg (fun z => z*z*z) hx
    have := congrArg (fun z => z * (x^2 * PPT.Analytic.total (List.finRange m)
      (fun j => L.re (sq (traceRow Y i j))))) hx
    grind

def weight (L : Readout K R) (a : Fin m → K) (i : Fin m) := L.re (sq (a i))

theorem coefficient_scalar (L : Readout K R) {c : R} (hr : c*((n:R)+1) = (n:R)-1) :
    ∃ C : K, C*((n:K)+1) = (n:K)-1 ∧ bar C = C ∧ L.re C = c := by
  let C := ((n:K)-1)/((n:K)+1)
  have hc : C*((n:K)+1) = (n:K)-1 :=
    Field.div_mul_cancel (natural_succ_ne_zero (K := K) n)
  have hb := (coefficient hc).real
  rw [Hermitian.bar_add,Hermitian.bar_one] at hb
  have h : bar C = C := by grind
  have t := congrArg L.re hc
  rw [L.real_mul _ _ h,L.add,L.sub,L.natural,L.one] at t
  have hn := natCast_nonneg (R := R) (a := n)
  have hp : 0 < (n:R)+1 := by grind
  refine ⟨C,hc,h,?_⟩
  apply Std.IsPartialOrder.le_antisymm
  · apply PPT.Analytic.cancel_pos hp
    grind
  · apply PPT.Analytic.cancel_pos hp
    grind

theorem real_pencil_bound (L : Readout K R)
    (X : Fin m → Matrix n K)
    (ppt : IsPPT (density (Frame.fin m).opt.items (attach (eye n K) X)))
    {c : R} (hr : c*((n:R)+1) = (n:R)-1) :
    (n:R)*(n:R)*c + 2*c*PPT.Analytic.total (List.finRange m)
        (fun i => L.re (sq (tr (Frame.fin n) (X i)))) ≤
      PPT.Analytic.total (List.finRange m) (fun i => PPT.Analytic.total (List.finRange m)
        (fun j => L.re (sq (traceRow X i j)))) := by
  obtain ⟨C,hc,hb,hr⟩ := coefficient_scalar L hr
  have t := L.pos _ (ppt_pencil_bound (Frame.fin m) X ppt hc).cone
  have h2 : bar (2:K) = 2 := by
    rw [show (2:K)=1+1 by grind,Hermitian.bar_add,Hermitian.bar_one]
  have hn := (Squares.natural (K := K) n).real
  rw [L.sub,L.add,Semiring.mul_assoc (n:K) (n:K) C,Semiring.mul_assoc (2:K) C,
    L.real_mul _ _ hn,L.real_mul _ _ hn,L.real_mul _ _ h2,L.real_mul _ _ hb,
    L.natural,L.two,hr] at t
  simp only [Frame.fin,L.total_real] at t
  unfold traceRow
  simp only [Frame.fin]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem scaled_energy (L : Readout K R) (x : R) (a : Fin m → K) (Y : Fin m → Matrix n K) :
    PPT.Analytic.energy (List.finRange m) (weight L a) (rows L x Y) =
      x^2 * PPT.Analytic.total (List.finRange m) (fun i =>
       PPT.Analytic.total (List.finRange m) (fun j =>
        L.re (sq (traceRow (fun k => smul (a k) (Y k)) i j)))) := by
  unfold PPT.Analytic.energy
  rw [← PPT.Analytic.total_scale]
  apply congrArg (PPT.Analytic.total _)
  funext i
  rw [← PPT.Analytic.total_scale]
  apply congrArg (PPT.Analytic.total _)
  funext j
  unfold weight rows traceRow
  rw [smul_mul,mul_smul,tr_smul,tr_smul,L.sq_product,L.sq_product]
  grind

/-- The normalized estimate and row contraction together, without
a spectral split of I+T or an assumption of row contraction.
The scalars aᵢ multiply the pencil matrices Yᵢ; their squared moduli
are the weights. The trace of the distinguished matrix is supplied
in normalized units. -/
theorem matrix_estimates (L : Readout K R) (alg : EigenvalueExists K)
    (a : Fin m → K) (Y : Fin m → Matrix n K)
    (ppt : IsPPT (density (Frame.fin m).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (i : Fin m)
    {x c μ : R} (hx : (n:R)*x = 1) (hp : 0 < x)
    (hr : c*((n:R)+1) = (n:R)-1) (hc : 0 ≤ c)
    (ht : μ^2 = x^2 * L.re (sq (tr (Frame.fin n) (Y i)))) :
    c + 2*c*weight L a i*μ^2 ≤
        PPT.Analytic.energy (List.finRange m) (weight L a) (rows L x Y) ∧
      PPT.Analytic.RowData (List.finRange m) (rows L x Y) ∧
      (∀ j, 0 ≤ weight L a j) := by
  refine ⟨?_,normalized_rows L alg Y disk hx hp,fun j => L.pos _ (Hermitian.cone_norm _)⟩
  let X := fun k => smul (a k) (Y k)
  have he := real_pencil_bound L X ppt hr
  have eb := mul_le_mul_of_nonneg_left he (sq_nonneg (a := x))
  have hi := PPT.Analytic.each_le_total (List.finRange m)
    (f := fun j => L.re (sq (tr (Frame.fin n) (X j))))
    (fun j _ => L.pos _ (Hermitian.cone_norm _)) (List.mem_finRange i)
  have h0 := mul_le_mul_of_nonneg_left hi (mul_nonneg (show 0 ≤ 2*c by grind) (sq_nonneg (a := x)))
  have ht' : L.re (sq (tr (Frame.fin n) (X i))) =
      weight L a i * L.re (sq (tr (Frame.fin n) (Y i))) := by
    unfold X weight
    rw [tr_smul,L.sq_product]
  rw [ht'] at h0
  have z := congrArg (fun t => c*t^2) hx
  have t := congrArg (fun t => 2*c*weight L a i*t) ht
  rw [scaled_energy]
  unfold X at eb h0
  grind

/-- An interface matching the leading entry and tail used by the
finite-dimensional scalar estimates. The normalization, order of
the weights and the leading entry definition are data, not conclusions. -/
theorem leading_estimates (L : Readout K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y)
    {x c β α μ : R} (hx : (n:R)*x = 1) (hp : 0 < x)
    (hr : c*((n:R)+1) = (n:R)-1) (hc : 0 ≤ c)
    (ht : μ^2 = x^2 * L.re (sq (tr (Frame.fin n) (Y 0))))
    (hw : ∀ i, weight L a i ≤ weight L a 0)
    (h₀ : weight L a 0 = 1-β)
    (hβ : PPT.Analytic.total ((List.finRange m).map Fin.succ) (weight L a) = β)
    (hα : x^2 * L.re (sq (traceSq (Y 0))) = (1-x+α*x)^2) :
    ∃ (I : Type) (i : I) (J : List I) (w : I → R) (G : I → I → R),
      c+2*c*(1-β)*μ^2 ≤ PPT.Analytic.energy (i::J) w G ∧
      PPT.Analytic.RowData (i::J) G ∧ (∀ j ∈ i::J, 0 ≤ w j) ∧
      (∀ j ∈ i::J, w j ≤ 1-β) ∧ w i = 1-β ∧ PPT.Analytic.total J w = β ∧
      G i i = (1-x+α*x)^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := matrix_estimates L alg a Y ppt disk 0 hx hp hr hc ht
  rw [List.finRange_succ,h₀] at h₁
  rw [List.finRange_succ] at h₂
  exact ⟨Fin (m+1),0,(List.finRange m).map Fin.succ,weight L a,rows L x Y,
    h₁,h₂,fun j _ => h₃ j,fun j _ => by rw [← h₀]; exact hw j,h₀,hβ,hα⟩

end PPT.Inertia


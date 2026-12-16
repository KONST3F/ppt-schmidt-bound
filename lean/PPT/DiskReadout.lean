import PPT.RealPencil
import PPT.Analytic.Defect

/-!
# Signed disk data from the first pencil matrix

The deflation lemma produces the eigenvalues and both trace sums.
The elementary coordinate laws for real and imaginary parts then give
the unit-disk constraint, the defect identity, the imaginary trace and
a signed index of the required parity. No eigenvalue list or split count
is an input.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
noncomputable section
open Classical

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I : Type} {n m : Nat}

structure Coordinates (K : Type) (R : Type u) [Field K] [Hermitian K] [CommRing R] [LE R]
    extends Readout K R where
  im : K → R
  im_zero : im 0 = 0
  im_add : ∀ x y, im (x+y) = im x + im y
  norm : ∀ z, re (sq z) = (re z)^2 + (im z)^2
  second : ∀ z, re (z*z) = (re z)^2 - (im z)^2

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Coordinates.total_im (L : Coordinates K R) (s : List I) (f : I → K) :
    L.im (total s f) = PPT.Analytic.total s (fun i => L.im (f i)) := by
  induction s with
  | nil => exact L.im_zero
  | cons i s ih =>
    change L.im (f i + total s f) = L.im (f i) + PPT.Analytic.total s (fun i => L.im (f i))
    rw [L.im_add,ih]

def magnitude (x : R) := if x < 0 then -x else x

def direction (x : R) := if x < 0 then -1 else (1:R)

theorem magnitude_laws (x : R) :
    0 ≤ magnitude x ∧ (direction x = 1 ∨ direction x = -1) ∧
    direction x * magnitude x = x ∧ (magnitude x)^2 = x^2 ∧
    (x = magnitude x ∨ x = -magnitude x) := by
  unfold magnitude direction
  split <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem signed_count (s : List I) (ε : I → R) (h : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ v : Nat, v ≤ s.length ∧ v%2 = s.length%2 ∧
      (PPT.Analytic.total s ε = (v:R) ∨ PPT.Analytic.total s ε = -(v:R)) := by
  induction s with
  | nil => exact ⟨0,by simp,by simp,.inl Semiring.natCast_zero.symm⟩
  | cons i s ih =>
    obtain ⟨v,hv,hp,ht⟩ := ih
    rw [List.length_cons,PPT.Analytic.total_cons]
    by_cases same : ε i + PPT.Analytic.total s ε = (v:R) + 1 ∨
        ε i + PPT.Analytic.total s ε = -((v:R) + 1)
    · exact ⟨v+1,by omega,by omega,by rw [Semiring.natCast_succ]; exact same⟩
    · have hh := h i
      cases v with
      | zero => rw [Semiring.natCast_zero] at ht same; grind
      | succ v =>
        rw [Semiring.natCast_succ] at ht same
        exact ⟨v,by omega,by omega,by grind⟩

omit [Hermitian K] in
theorem pencil_at_spike (Y : Fin m → Matrix n K) (i : Fin m) :
    combination (List.finRange m) Y (spike i 1) = Y i := by
  rw [combination_spike]
  funext k l
  exact Semiring.one_mul _

theorem unit_disk (Y : Fin m → Matrix n K) (h : DiskTest Y)
    (i : Fin m) (z : K) (e : HasEigenvalue (Y i) z) :
    Hermitian.cone (1 - sq z) := by
  have t := h (spike i 1) z (by rw [pencil_at_spike]; exact e)
  rw [normSq_spike,sq,Hermitian.bar_one,Semiring.one_mul] at t
  exact t

theorem unit_parts (L : Coordinates K R) (Y : Fin m → Matrix n K) (h : DiskTest Y)
    (i : Fin m) (z : K) (e : HasEigenvalue (Y i) z) :
    (magnitude (L.re z))^2 + (L.im z)^2 ≤ 1 := by
  have t := L.pos _ (unit_disk Y h i z e)
  rw [L.toReadout.sub,L.one,L.norm] at t
  rw [(magnitude_laws _).2.2.2.1]
  grind

def SignedData (v : Nat) (x : R) (s : List I) (ε u : I → R) : Prop :=
  (∀ i ∈ s, 0 ≤ u i ∧ (ε i = 1 ∨ ε i = -1)) ∧
  (PPT.Analytic.total s ε = (v:R) ∨ PPT.Analytic.total s ε = -(v:R)) ∧
  (PPT.Analytic.total s (fun i => ε i*u i) = x ∨
    PPT.Analytic.total s (fun i => ε i*u i) = -x)

def realTrace (L : Coordinates K R) (A : Matrix n K) :=
  magnitude (L.re (tr (Frame.fin n) A))

def imTrace (L : Coordinates K R) (A : Matrix n K) (ξ : R) :=
  ξ * magnitude (L.im (tr (Frame.fin n) A))

def defect (L : Coordinates K R) (A : Matrix n K) := (n:R) - L.re (traceSq A)

theorem signed_disk_given (L : Coordinates K R)
    (Y : Fin m → Matrix n K) (h : DiskTest Y) (i : Fin m)
    {ξ : R} (hd : (n:R)*ξ = 1) (z : Fin n → K)
    (hz : ∀ j, HasEigenvalue (Y i) (z j))
    (ht : tr (Frame.fin n) (Y i) = sigma z)
    (hs : traceSq (Y i) = sigma (fun j => z j * z j)) :
    ∃ v : Nat,
      v ≤ n ∧ v%2 = n%2 ∧
      PPT.Analytic.DiskData ξ (1-defect L (Y i)) (imTrace L (Y i) ξ)
        (List.finRange n) (fun j => magnitude (L.re (z j))) (fun j => L.im (z j)) ∧
      SignedData v (realTrace L (Y i)) (List.finRange n)
        (fun j => direction (L.re (z j))) (fun j => magnitude (L.re (z j))) := by
  rw [sigma_total] at ht hs
  obtain ⟨v,hv,hp,hε⟩ := signed_count (List.finRange n)
    (fun j => direction (L.re (z j))) (fun j => (magnitude_laws _).2.1)
  rw [List.length_finRange] at hv hp
  refine ⟨v,hv,hp,⟨by rw [List.length_finRange]; exact hd,
    fun j _ => unit_parts L Y h i _ (hz j),?_,?_⟩,
    ⟨fun j _ => ⟨(magnitude_laws _).1,(magnitude_laws _).2.1⟩,hε,?_⟩⟩
  · have eq (j : Fin n) : 1 - (magnitude (L.re (z j)))^2 + (L.im (z j))^2 =
        1 - L.re (z j * z j) := by
      rw [L.second,(magnitude_laws _).2.2.2.1]
      grind
    simp only [eq,PPT.Analytic.total_sub,PPT.Analytic.total_const,List.length_finRange,
      defect,hs,L.toReadout.total_real]
    grind
  · unfold imTrace
    rw [ht,L.total_im]
    have m2 := (magnitude_laws (PPT.Analytic.total (List.finRange n)
      (fun j => L.im (z j)))).2.2.2.1
    have := congrArg (fun t => ξ^2*t) m2
    grind
  · have eq (j : Fin n) : direction (L.re (z j))*magnitude (L.re (z j)) = L.re (z j) :=
      (magnitude_laws _).2.2.1
    simp only [eq,realTrace,ht,L.toReadout.total_real]
    exact (magnitude_laws _).2.2.2.2

theorem signed_disk (L : Coordinates K R) (alg : EigenvalueExists K)
    (Y : Fin m → Matrix n K) (h : DiskTest Y) (i : Fin m)
    {ξ : R} (hd : (n:R)*ξ = 1) :
    ∃ (z : Fin n → K) (v : Nat), (∀ j, HasEigenvalue (Y i) (z j)) ∧
      v ≤ n ∧ v%2 = n%2 ∧
      PPT.Analytic.DiskData ξ (1-defect L (Y i)) (imTrace L (Y i) ξ)
        (List.finRange n) (fun j => magnitude (L.re (z j))) (fun j => L.im (z j)) ∧
      SignedData v (realTrace L (Y i)) (List.finRange n)
        (fun j => direction (L.re (z j))) (fun j => magnitude (L.re (z j))) := by
  obtain ⟨z,hz,ht,hs⟩ := spectral_moments alg (Y i)
  obtain ⟨v,hv,hp,hL,hε⟩ := signed_disk_given L Y h i hd z hz ht hs
  exact ⟨z,v,hz,hv,hp,hL,hε⟩

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem leading_entry (L : Coordinates K R) (D : Matrix n K) (hphase : L.im (traceSq D) = 0)
    {ξ : R} (hd : (n:R)*ξ = 1) :
    ξ^2 * L.re (sq (traceSq D)) = (1-ξ+(1-defect L D)*ξ)^2 := by
  rw [L.norm,hphase]
  have e : 1-ξ+(1-defect L D)*ξ = L.re (traceSq D)*ξ := by unfold defect; grind
  rw [e]
  grind

theorem real_trace_bound (L : Coordinates K R) (D : Matrix n K)
    {ξ μ : R} (hd : (n:R)*ξ = 1) (hm : 0 ≤ μ)
    (ht : μ^2 = ξ^2 * L.re (sq (tr (Frame.fin n) D))) :
    0 ≤ realTrace L D ∧ realTrace L D ≤ μ*(n:R) := by
  refine ⟨(magnitude_laws _).1,?_⟩
  apply PPT.Analytic.of_sq (mul_nonneg hm (natCast_nonneg (R := R) (a := n)))
  rw [L.norm] at ht
  unfold realTrace
  rw [(magnitude_laws _).2.2.2.1]
  have h := congrArg (fun z => z*(n:R)^2) ht
  have g := congrArg (fun z => z^2 *
    ((L.re (tr (Frame.fin n) D))^2 + (L.im (tr (Frame.fin n) D))^2)) hd
  have := sq_nonneg (a := L.im (tr (Frame.fin n) D))
  grind

end
end PPT.Inertia


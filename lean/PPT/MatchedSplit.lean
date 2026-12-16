import PPT.RealPressure
import PPT.MatrixDomain

/-!
# Linking the sign index to the same leading matrix

With a supplied diagonal presentation of the leading matrix, the sign
imbalance used in the domain estimates comes from precisely the same
split as the averaged pressure. Neither a diagonalization of a new PPT
matrix nor the spectrum of its exchange sandwich is assumed.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section

variable {K : Type} [Field K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I Θ : Type} {n m : Nat}

theorem diagonal_right (V : Matrix n K) (z : Fin n → K) (i j : Fin n) :
    mul (Frame.fin n) V (diagonal z) i j = V i j * z j := by
  change total (List.finRange n) (fun k => V i k * (if k = j then z k else 0)) = _
  rw [← sigma_total,← sigma_extract j (fun k => V i k * z k)]
  apply congrArg sigma
  funext k
  grind

theorem diagonal_trace (z : Fin n → K) :
    tr (Frame.fin n) (diagonal z) = sigma z := by
  change total (List.finRange n) (fun i => (if i=i then z i else 0)) = _
  simp only [ite_true,sigma_total]

theorem diagonal_square (z : Fin n → K) :
    mul (Frame.fin n) (diagonal z) (diagonal z) = diagonal (fun i => z i * z i) := by
  funext i j
  rw [diagonal_right]
  unfold diagonal
  grind

theorem diagonal_product (V W : Matrix n K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K) :
    mul (Frame.fin n) (mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W)) V =
      mul (Frame.fin n) V (diagonal z) := by
  rw [mul_assoc_rect,mul_assoc_rect,h,eye_right]

theorem conjugate_trace (V W : Matrix n K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K) :
    tr (Frame.fin n) (mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W)) = sigma z := by
  rw [tr_cycle,mul_assoc_rect,h,eye_right,diagonal_trace]

theorem diagonal_data (Y V W : Matrix n K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hd : Y = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W)) :
    (∀ i, HasEigenvalue Y (z i)) ∧ tr (Frame.fin n) Y = sigma z ∧
       traceSq Y = sigma (fun i => z i * z i) := by
  subst Y
  have hp := diagonal_product V W z h
  refine ⟨?_,conjugate_trace V W z h,?_⟩
  · intro j
    refine ⟨fun i => V i j,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have hv : ∀ i, V i j = 0 := by
        intro i
        exact Classical.byContradiction (fun hh => hn ⟨i,hh⟩)
      have hm := congrFun (congrFun h j) j
      simp only [mul,hv,Semiring.mul_zero,total_zero,eye,ite_true] at hm
      grind
    · intro i
      have he := congrFun (congrFun hp i) j
      rw [diagonal_right] at he
      rw [sigma_total]
      exact he.trans (by grind)
  · unfold traceSq
    rw [← mul_assoc_rect _ _ (mul _ V _) V _,hp,mul_assoc_rect,
      ← mul_assoc_rect _ _ (diagonal _) (diagonal _) W,diagonal_square,conjugate_trace _ _ _ h]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_imbalance (s : List I) (e : I → Bool) :
    PPT.Analytic.total s (fun i => (sign (e i):R)) =
      ((s.filter e).length:R) - ((s.filter (fun i => !(e i))).length:R) := by
  induction s with
  | nil => simp only [PPT.Analytic.total_nil,List.filter_nil,List.length_nil,Semiring.natCast_zero]; grind
  | cons i s ih =>
    rw [PPT.Analytic.total_cons,ih]
    cases he : e i <;>
      simp only [sign,he,List.filter_cons,Bool.false_eq_true,Bool.not_false,Bool.not_true,
        ite_true,ite_false,List.length_cons,Semiring.natCast_succ] <;> grind

theorem squared_imbalance (x : Fin n → R) (e : Fin n → Bool) (v : Nat)
    (hside : ∀ i, if e i then 0 < x i else x i < 0)
    (ht : PPT.Analytic.total (List.finRange n) (fun i => direction (x i)) = (v:R) ∨
      PPT.Analytic.total (List.finRange n) (fun i => direction (x i)) = -(v:R)) :
    ((plusCount e:R) - (minusCount e:R))^2 = (v:R)^2 := by
  have he : (fun i => direction (x i)) = (fun i => (sign (e i):R)) := by
    funext i
    have := hside i
    unfold sign direction
    grind
  rw [he,total_imbalance] at ht
  change (plusCount e:R) - (minusCount e:R) = (v:R) ∨
    (plusCount e:R) - (minusCount e:R) = -(v:R) at ht
  grind

variable [Hermitian K] [PPT.Finite.Roots R]

/-- The β, δ, x and m of the scalar control region, now identified
with the sign count of the *given* diagonal presentation. -/
theorem controls_of_diagonalization (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0)))
    (V W : Matrix n K) (z : Fin n → K) (e : Fin n → Bool)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W))
    (hside : ∀ i, if e i then 0 < L.re (z i) else L.re (z i) < 0) :
    ∃ v : Nat, v ≤ n ∧ v%2 = n%2 ∧
      ((plusCount e:R)-(minusCount e:R))^2 = (v:R)^2 ∧
      ∃ s : PPT.Finite.Controls R n v,
        s.β = 1 - weight L.toReadout a 0 ∧ s.δ = defect L (Y 0) ∧
        s.x = realTrace L (Y 0) ∧ s.m = PPT.Finite.traceBudget (n:R) s.β s.δ := by
  obtain ⟨hz,ht,hq⟩ := diagonal_data _ V W z h hdiag
  obtain ⟨v,hv,hpar,hε,rest⟩ := controls_of_moments L alg a Y ppt disk hd hw hs hphase hreal
    z hz ht hq
  exact ⟨v,hv,hpar,squared_imbalance _ e v hside hε.2.1,rest⟩

open Classical in
def positiveSide (x : R) : Bool := decide (0 < x)

/-- In particular, the division into two strict half-planes is not
a further spectral hypothesis; no eigenvalue of this list has zero
real part. -/
theorem split_of_diagonalization (L : Coordinates K R) (alg : EigenvalueExists K)
    (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K)
    (ppt : IsPPT (density (Frame.fin (m+1)).opt.items
      (attach (eye n K) (fun i => smul (a i) (Y i)))))
    (disk : DiskTest Y) (hd : 6 ≤ n)
    (hw : ∀ i, weight L.toReadout a i ≤ weight L.toReadout a 0)
    (hs : PPT.Analytic.total (List.finRange (m+1)) (weight L.toReadout a) = 1)
    (hphase : L.im (traceSq (Y 0)) = 0) (hreal : 0 ≤ L.re (traceSq (Y 0)))
    (V W : Matrix n K) (z : Fin n → K)
    (h : mul (Frame.fin n) W V = eye n K)
    (hdiag : Y 0 = mul (Frame.fin n) V (mul (Frame.fin n) (diagonal z) W)) :
    let e := fun i => positiveSide (L.re (z i))
    (∀ i, if e i then 0 < L.re (z i) else L.re (z i) < 0) ∧
    ∃ v : Nat, v ≤ n ∧ v%2 = n%2 ∧
      ((plusCount e:R)-(minusCount e:R))^2 = (v:R)^2 ∧
      ∃ s : PPT.Finite.Controls R n v,
        s.β = 1 - weight L.toReadout a 0 ∧ s.δ = defect L (Y 0) ∧
        s.x = realTrace L (Y 0) ∧ s.m = PPT.Finite.traceBudget (n:R) s.β s.δ := by
  dsimp only
  suffices hh : ∀ i, if positiveSide (L.re (z i)) then 0 < L.re (z i) else L.re (z i) < 0 from
    ⟨hh,controls_of_diagonalization L alg a Y ppt disk hd hw hs hphase hreal
        V W z (fun i => positiveSide (L.re (z i))) h hdiag hh⟩
  obtain ⟨hz,ht,hq⟩ := diagonal_data _ V W z h hdiag
  obtain ⟨_,_,_,_,s,_,hδ,_,_⟩ := controls_of_moments L alg a Y ppt disk hd hw hs hphase hreal
    z hz ht hq
  have hD := PPT.Finite.six (R := R) hd
  obtain ⟨hx,hξ,_⟩ := PPT.Finite.reciprocal hD
  obtain ⟨_,_,_,hL,_⟩ := signed_disk_given L Y disk 0 hx z hz ht hq
  have hb := (PPT.Analytic.disk_bounds hξ hL).2.2
  have hα := s.delta.2
  rw [hδ] at hα
  have hp := PPT.Finite.pos_div (show (0:R) < 1 by grind) (show (0:R) < 3*n by grind)
  intro i
  have hi := hb i (List.mem_finRange i)
  rw [(magnitude_laws _).2.2.2.1] at hi
  simp only [positiveSide,decide_eq_true_eq]
  grind

end
end PPT.Inertia


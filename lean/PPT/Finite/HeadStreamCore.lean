import PPT.Finite.CircleUniform

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Finite-band decomposition for the leading even harmonics

Multiplication by the unit angular wave converts the leading even
modes to the existing one-sided streams without changing their norms.
The leading derivative then has coefficient 2ε(k+1), not 2εk+ε.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}
variable {A : Angles E} {e : Bool}

def addStream (F G : Stream A e) : Stream A e where
  coeff k := F.coeff k+G.coeff k
  rem k t := F.rem k t+G.rem k t
  regular k := A.add (F.regular k) (G.regular k)
  silent k := by
    simp only [Semiring.left_distrib]
    exact silent_add (F.silent k) (G.silent k)
  shift k t := by rw [F.shift k t,G.shift k t]; grind

def headFreq (e : Bool) (k : Nat) : K := signK e*(2*(k:K)+2)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem headFreq_square (L : Readout K R) (e : Bool) (k : Nat) :
    L.re (sq (headFreq (K := K) e k)) = (2*(k:R)+2)^2 := by
  have hw : (2*(k:K)+2)=(↑(k+k+2):K) := by
    rw [Semiring.natCast_add,Semiring.natCast_add]
    grind
  have he : sq (signK (K := K) e)=1 := by
    rw [sq,sign_bar]
    cases e <;> simp only [signK,↓reduceIte] <;> grind
  unfold headFreq
  rw [sq_mul,he,Semiring.one_mul,hw,sq,(Squares.natural _).real,L.real_mul _ _
    (Squares.natural _).real,L.natural,Semiring.natCast_add,Semiring.natCast_add]
  grind

def headWeight (a : R) (j : Nat) : R := (2*(j:R)+2)^2-a

theorem headWeight_nn {a : R} (ha : a ≤ 4) (j : Nat) : 0 ≤ headWeight a j := by
  have hn := natCast_nonneg (R:=R) (a:=j)
  have he := le_sq (show (0:R) ≤ 2 by grind) (show (2:R) ≤ 2*(j:R)+2 by grind)
  unfold headWeight
  grind

variable (L : Readout K R) (F G : Stream A e)

def headRelated : Prop := ∀ j, G.coeff j=headFreq e j*F.coeff j

def headPartial (a : R) (N : Nat) :=
  PPT.Analytic.total (List.range N) (fun j => headWeight a j*L.re (sq (F.coeff j)))

def headEnergy (a : R) (k : Nat) :=
  L.re (mass E (G.rem k)) - a*L.re (mass E (F.rem k))

theorem stream_step (k : Nat) :
    mass E (F.rem k)=sq (F.coeff k)+mass E (F.rem (k+1)) := by
  have hr : A.regular (fun t => A.w e t*F.rem (k+1) t) :=
    A.mul (A.regular_w e) (F.regular _)
  have he (t : Θ) : bar (A.u e t)*(A.w e t*F.rem (k+1) t)=A.u e t*F.rem (k+1) t := by
    have hu := A.unit_u e t
    unfold sq at hu
    unfold Angles.w
    grind
  have ha := split_projection A.toTestMean (A.u e) (fun t => A.w e t*F.rem (k+1) t)
    (A.regular_u e) hr (A.unit_u e) (by simp only [he,(F.silent _).mean]) (F.coeff k)
  simp only [← F.shift k] at ha
  rw [mass_unit _ _ (A.unit_w e)] at ha
  exact ha

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem head_step (h : headRelated F G) (a : R) (k : Nat) :
    headEnergy L F G a k = headWeight a k*L.re (sq (F.coeff k)) +
      headEnergy L F G a (k+1) := by
  unfold headEnergy headWeight
  rw [stream_step G,stream_step F,L.add,L.add,h k,L.sq_product,headFreq_square]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem head_partial_step (a : R) (N : Nat) :
    headPartial L F a (N+1) = headPartial L F a N + headWeight a N*L.re (sq (F.coeff N)) := by
  unfold headPartial
  rw [List.range_succ,total_append_real,PPT.Analytic.total_cons,PPT.Analytic.total_nil]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem head_full_split (h : headRelated F G) (a : R) (N : Nat) :
    headEnergy L F G a 0 = headPartial L F a N + headEnergy L F G a N := by
  induction N with
  | zero => simp only [headPartial,List.range_zero,PPT.Analytic.total_nil,AddCommMonoid.zero_add]
  | succ N ih => rw [ih,head_step L F G h a N,head_partial_step L F a N]; grind

theorem head_partial_mono {a : R} (ha : a ≤ 4) {M N : Nat} (h : M≤N) :
    headPartial L F a M ≤ headPartial L F a N := by
  induction N with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact le_refl _
  | succ N ih =>
    by_cases hn : M=N+1
    · rw [hn]; exact le_refl _
    · have hM : M≤N := by omega
      have hh := ih hM
      have hp := mul_nonneg (headWeight_nn ha N) (L.pos _ (Hermitian.cone_norm (F.coeff N)))
      change 0 ≤ headWeight a N*L.re (sq (F.coeff N)) at hp
      rw [head_partial_step]
      grind

theorem head_energy_le (hR : Arch R) (h : headRelated F G) {a M : R} (ha : 0 ≤ a)
    (hG : Decays L E G.rem) (hm : ∀ N, headPartial L F a N ≤ M) :
    headEnergy L F G a 0≤M := by
  obtain ⟨C,hC⟩ := hG
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,hk⟩ := hR _ C (show 0<headEnergy L F G a 0-M by grind)
  let N := k+k+k
  have hh := head_full_split L F G h a N
  have hu := A.toTestMean.mass_nn L (F.regular N)
  have hnum := mul_nonneg ha hu
  have hm' := hm N
  have h0 : headEnergy L F G a 0-M ≤ L.re (mass E (G.rem N)) := by
    rw [hh]
    unfold headEnergy
    grind
  have hp := mul_le_mul_of_nonneg_left h0 (natCast_nonneg (R:=R) (a:=k))
  have hC' := hC k
  change (k:R)*L.re (mass E (G.rem N)) ≤ C at hC'
  grind

theorem head_partial_le_energy (hR : Arch R) (h : headRelated F G) {a : R}
    (ha : 0≤a) (ha' : a≤4) (hF : Decays L E F.rem) (N : Nat) :
    headPartial L F a N ≤ headEnergy L F G a 0 := by
  obtain ⟨C,hC⟩ := hF
  apply Classical.byContradiction
  intro hn
  let Δ := headPartial L F a N-headEnergy L F G a 0
  have hΔ : 0<Δ := by unfold Δ; grind
  obtain ⟨k,hk⟩ := hR Δ (a*C) hΔ
  let l := k+N
  let j := l+l+l
  have hΔ0 : 0≤Δ := by grind
  have hm := head_partial_mono L F ha' (show N≤j by unfold j l; omega)
  have he := head_full_split L F G h a j
  have hG := A.toTestMean.mass_nn L (G.regular j)
  have hu : Δ ≤ a*L.re (mass E (F.rem j)) := by
    unfold Δ
    rw [he]
    unfold headEnergy
    grind
  have hp := mul_le_mul_of_nonneg_left hu (natCast_nonneg (R:=R) (a:=l))
  have hC' := hC l
  change (l:R)*L.re (mass E (F.rem j)) ≤ C at hC'
  have hh := mul_le_mul_of_nonneg_left hC' ha
  have hkl : (k:R)*Δ ≤ (l:R)*Δ := by
    unfold l
    rw [Semiring.natCast_add]
    have := mul_nonneg (natCast_nonneg (R:=R) (a:=N)) hΔ0
    grind
  grind

end Phase

end
end PPT.Finite

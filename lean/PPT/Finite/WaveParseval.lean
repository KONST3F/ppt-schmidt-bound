import PPT.Finite.WaveEigen

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Signed Parseval upper envelope

Only an upper bound is needed. The fundamental band has negative
weight; the shifted resolvent remainder can also be dropped. A
threefold subsequence controls the remaining derivative error.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}
variable {A : Angles E}

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem frequency_square (L : Readout K R) (e : Bool) (k : Nat) :
    L.re (sq (frequency (K := K) e k))=(2*(k:R)+1)^2 := by
  have hw : (2*(k:K)+1)=(↑(k+k+1):K) := by
    rw [Semiring.natCast_add,Semiring.natCast_add,Semiring.natCast_one]
    grind
  have he : sq (PPT.Bridge.Harmonics.signK (K := K) e)=1 := by
    rw [sq,sign_bar]
    cases e <;> simp only [PPT.Bridge.Harmonics.signK,↓reduceIte] <;> grind
  unfold frequency
  rw [sq_mul,he,Semiring.one_mul,hw,sq,(Squares.natural _).real,L.real_mul _ _
    (Squares.natural _).real,L.natural,Semiring.natCast_add,Semiring.natCast_add,
    Semiring.natCast_one]
  grind

variable (L : Coordinates K R) (F G : ∀ e : Bool, Stream A e)

def related : Prop :=
  ∀ e k, (G e).coeff k=frequency e k*(F e).coeff k

def signedEnergy (k : Nat) :=
  L.re (mass E (residual G k)) - 17/10*L.re (mass E (residual F k))

def streamModes (e : Bool) (j : Nat) := read L ((F e).coeff (j+1))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem related_power (h : related F G) (k : Nat) :
    L.re (powerAt G k) = (2*(k:R)+1)^2*L.re (powerAt F k) := by
  unfold powerAt
  rw [h,h,L.add,L.add,L.toReadout.sq_product,L.toReadout.sq_product,
    frequency_square,frequency_square]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem signed_step (h : related F G) (k : Nat) :
    signedEnergy L F G k =
      ((2*(k:R)+1)^2-17/10)*L.re (powerAt F k)+signedEnergy L F G (k+1) := by
  unfold signedEnergy
  rw [residual_mass G k,residual_mass F k,L.add,L.add,related_power L F G h]
  grind

theorem finite_split (h : related F G) (N : Nat) :
    signedEnergy L F G 0 ≤ combined N (streamModes L F) + signedEnergy L F G (N+1) := by
  induction N with
  | zero =>
    have h0 := signed_step L F G h 0
    rw [Semiring.natCast_zero] at h0
    have hp : 0 ≤ L.re (powerAt F 0) := by
      unfold powerAt
      rw [L.add]
      have h₁ : 0 ≤ L.re (sq ((F true).coeff 0)) := L.pos _ (Hermitian.cone_norm _)
      have h₂ : 0 ≤ L.re (sq ((F false).coeff 0)) := L.pos _ (Hermitian.cone_norm _)
      grind
    simp only [combined,band,List.range_zero,PPT.Analytic.total_nil]
    grind
  | succ N ih =>
    have he := signed_step L F G h (N+1)
    rw [Semiring.natCast_succ,powerAt,L.add,read_norm,read_norm] at he
    have hband (e : Bool) : band (N+1) (streamModes L F e) =
        band N (streamModes L F e) + modeWeight R N * norm (read L ((F e).coeff (N+1))) := by
      unfold band
      rw [List.range_succ,total_append_real,PPT.Analytic.total_cons,PPT.Analytic.total_nil]
      unfold streamModes
      grind
    unfold combined at *
    rw [hband,hband]
    unfold modeWeight
    grind

theorem parseval_upper (hR : Arch R) (h : related F G)
    (hg : ∀ e, Decays L.toReadout E (G e).rem)
    (M : R) (hm : ∀ N, combined N (streamModes L F) ≤ M) :
    signedEnergy L F G 0 ≤ M := by
  obtain ⟨C,hC⟩ := residual_decay G hg
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,hk⟩ := hR _ C (show 0<signedEnergy L F G 0-M by grind)
  have hc : 0 ≤ C := by
    have h0 := hC 0
    rw [Semiring.natCast_zero] at h0
    grind
  have hpos : 0<k := by
    cases k with
    | zero => rw [Semiring.natCast_zero] at hk; grind
    | succ k => omega
  obtain ⟨N,hN⟩ : ∃ N, k+k+k=N+1 := ⟨k+k+k-1,by omega⟩
  have ht := finite_split L F G h N
  have hh := A.toTestMean.mass_nn L.toReadout (residual_regular F (N+1))
  have hm' := hm N
  have hu : signedEnergy L F G 0-M ≤ L.re (mass E (residual G (N+1))) := by
    unfold signedEnergy at *
    grind
  have hv := mul_le_mul_of_nonneg_left hu (natCast_nonneg (R := R) (a := k))
  have hw := hC k
  rw [hN] at hw
  grind

end Phase

end
end PPT.Finite

import PPT.Five.ModeWeights
import PPT.Finite.WaveMatrix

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
namespace Five
open PPT.Finite.Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}
section Parseval5
variable {A : Angles E}
variable (L : Coordinates K R) (F G : ∀ e : Bool, Stream A e)

def signedEnergy5 (k : Nat) :=
  L.re (mass E (residual G k)) - 3/2*L.re (mass E (residual F k))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem signed_step5 (h : related F G) (k : Nat) :
    signedEnergy5 L F G k =
      ((2*(k:R)+1)^2-3/2)*L.re (powerAt F k)+signedEnergy5 L F G (k+1) := by
  unfold signedEnergy5
  rw [residual_mass G k,residual_mass F k,L.add,L.add,related_power L F G h]
  grind

theorem finite_split5 (h : related F G) (N : Nat) :
    signedEnergy5 L F G 0 ≤ combined N (streamModes L F) + signedEnergy5 L F G (N+1) := by
  induction N with
  | zero =>
    have h0 := signed_step5 L F G h 0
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
    have he := signed_step5 L F G h (N+1)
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

theorem parseval_upper5 (hR : Arch R) (h : related F G)
    (hg : ∀ e, Decays L.toReadout E (G e).rem)
    (M : R) (hm : ∀ N, combined N (streamModes L F) ≤ M) :
    signedEnergy5 L F G 0 ≤ M := by
  obtain ⟨C,hC⟩ := residual_decay G hg
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,hk⟩ := hR _ C (show 0<signedEnergy5 L F G 0-M by grind)
  have hc : 0 ≤ C := by
    have h0 := hC 0
    rw [Semiring.natCast_zero] at h0
    grind
  have hpos : 0<k := by
    cases k with
    | zero => rw [Semiring.natCast_zero] at hk; grind
    | succ k => omega
  obtain ⟨N,hN⟩ : ∃ N, k+k+k=N+1 := ⟨k+k+k-1,by omega⟩
  have ht := finite_split5 L F G h N
  have hh := A.toTestMean.mass_nn L.toReadout (residual_regular F (N+1))
  have hm' := hm N
  have hu : signedEnergy5 L F G 0-M ≤ L.re (mass E (residual G (N+1))) := by
    unfold signedEnergy5 at *
    grind
  have hv := mul_le_mul_of_nonneg_left hu (natCast_nonneg (R := R) (a := k))
  have hw := hC k
  rw [hN] at hw
  grind



end Parseval5

section SpectralFamily
variable (A : Angles E) (L : Coordinates K R) (hR : Arch R)
variable {I : Type} (s : List I) (side : I → Bool) (lam b : I → K)
  (hs : ∀ i, Angles.Side L (side i) (lam i))

include hs hR in
theorem spectral_parseval5 (M : R) (hm : ∀ N, combined N (spectrumModes L s side lam b) ≤ M) :
    L.re (mass E (fun t => PPT.total s (fun i => A.rot (lam i) t*(b i*A.res (lam i) t)))) -
      3/2*L.re (mass E (fun t => PPT.total s (fun i => b i*A.res (lam i) t))) ≤ M := by
  have ha := spectral_start A L hR s side lam b hs
  rw [← funext (fun t => (ha t).2), ← funext (fun t => (ha t).1)]
  apply parseval_upper5 L _ _ hR (spectral_related A L hR s side lam b hs)
  · intro e
    exact sum_decay s _ (fun i => selected_decay A L hR (hs i) (b i) e)
  · have hh : streamModes L (spectralR A L hR s side lam b hs)=spectrumModes L s side lam b := by
      funext e j
      simp only [streamModes,spectralR,sumStream,selected_coeff,spectrumModes]
    rw [hh]
    exact hm


end SpectralFamily

section MatrixBridge
variable {n m : Nat}
variable [Roots R] (H : BalancedInput K R Θ n m) (A : Angles H.E)


def mixedPayoff5 (L : Coordinates K R) (E : Average Θ K)
    (A A' : Θ → Matrix n K) (B : Matrix n K) :=
  (1/(n:R))^2*(meanSquare L E A' B - 3/2*meanSquare L E A B)

omit [Roots R] in
theorem matrix_parseval5 (hR : Arch R) (hn : 0 < (n:R))
    (hs : ∀ i, Angles.Side H.coord (H.side i) (H.z i))
    (hr : ∀ t i, H.r t i=(A.c t+A.q t*H.z i)⁻¹) (B : Matrix n K) (M : R)
    (hm : ∀ N, combined N (matrixModes H B) ≤ M) :
    mixedPayoff5 H.coord H.E H.A (PPT.Finite.Phase.product H.A (H.turn A.c A.q)) B*(n:R)^2 ≤ M := by
  let b := diagonalWeights H.V H.W B
  have ha (t : Θ) : center (H.A t) B = PPT.total (List.finRange n) (fun i => b i*A.res (H.z i) t) := by
    rw [show H.A t = similar H.V H.W (H.r t) from H.common t,weighted_center]
    simp only [hr,Angles.res]
    rfl
  have hz (t : Θ) : center (PPT.Finite.Phase.product H.A (H.turn A.c A.q) t) B =
      PPT.total (List.finRange n) (fun i => A.rot (H.z i) t*(b i*A.res (H.z i) t)) := by
    unfold PPT.Finite.Phase.product BalancedInput.turn
    rw [show H.A t = similar H.V H.W (H.r t) from H.common t,similar_product _ _ H.inverse,weighted_center]
    apply congrArg (PPT.total _)
    funext i
    unfold BalancedInput.rotatedValue Angles.rot Angles.res b
    rw [hr]
    grind
  have h := spectral_parseval5 A H.coord hR (List.finRange n) H.side H.z b hs M hm
  unfold mixedPayoff5 meanSquare
  simp only [ha,hz]
  unfold TestMean.mass at h
  have he : (1/(n:R))*(n:R)=1 := Field.div_mul_cancel (by grind)
  have hh (x : R) : (1/(n:R))^2*x*(n:R)^2=x := by
    have := congrArg (fun y => y^2*x) he
    grind
  rw [hh]
  exact h


end MatrixBridge


#print axioms matrix_parseval5
end Five
end
end PPT.Finite


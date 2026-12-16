import PPT.Finite.WaveParseval

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Finite families of scalar resolvents

The coefficient vector is now explicit, with no free choice of its
values: the sign split is fixed by the leading eigenvalues.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}
variable (A : Angles E) (L : Coordinates K R) (hR : Arch R)
variable {u : Bool} {z : K}

def selectedRes (hu : Angles.Side L u z) (b : K) (e : Bool) : Stream A e :=
  if h : e=u then resStream A L hR (e := e) (h.symm ▸ hu) b else emptyStream A e

def selectedRot (hu : Angles.Side L u z) (b : K) (e : Bool) : Stream A e :=
  if h : e=u then rotStream A L hR (e := e) (h.symm ▸ hu) b else emptyStream A e

theorem selected_related (hu : Angles.Side L u z) (b : K) :
    related (selectedRes A L hR hu b) (selectedRot A L hR hu b) := by
  intro e k
  by_cases h : e=u
  · subst e
    simp only [selectedRes,selectedRot]
    rfl
  · simp only [selectedRes,selectedRot,dite_eq_right h,emptyStream,Semiring.mul_zero]

theorem selected_decay (hu : Angles.Side L u z) (b : K) (e : Bool) :
    Decays L.toReadout E (selectedRot A L hR hu b e).rem := by
  by_cases h : e=u
  · subst e
    simp only [selectedRot]
    exact rotated_decay A L hR hu b
  · simp only [selectedRot,dite_eq_right h]
    exact empty_decay _ _ _

theorem selected_coeff (hu : Angles.Side L u z) (b : K) (e : Bool) (k : Nat) :
    (selectedRes A L hR hu b e).coeff k =
    if e=u then coefficient e z b k else 0 := by
  by_cases h : e=u
  · subst e; simp only [selectedRes,ite_true]; rfl
  · simp only [selectedRes,ite_false,h]; rfl

theorem selected_start (hu : Angles.Side L u z) (b : K) (t : Θ) :
    (selectedRes A L hR hu b false).rem 0 t+(selectedRes A L hR hu b true).rem 0 t =
       b*A.res z t ∧
    (selectedRot A L hR hu b false).rem 0 t+(selectedRot A L hR hu b true).rem 0 t =
       A.rot z t*(b*A.res z t) := by
  cases u <;>
    simp only [selectedRes,selectedRot,↓reduceDIte,resStream,rotStream,emptyStream,
      Semiring.pow_zero,Semiring.natCast_zero] <;> grind

variable {I : Type} (s : List I) (side : I → Bool) (lam b : I → K)
  (hs : ∀ i, Angles.Side L (side i) (lam i))

def spectrumModes (e : Bool) (j : Nat) :=
  read L (PPT.total s (fun i =>
    if e=side i then coefficient e (lam i) (b i) (j+1) else 0))

def spectralR (hs : ∀ i, Angles.Side L (side i) (lam i)) (e : Bool) : Stream A e :=
  sumStream s (fun i => selectedRes A L hR (hs i) (b i) e)

def spectralZ (hs : ∀ i, Angles.Side L (side i) (lam i)) (e : Bool) : Stream A e :=
  sumStream s (fun i => selectedRot A L hR (hs i) (b i) e)

include hs in
theorem spectral_related :
    related (spectralR A L hR s side lam b hs) (spectralZ A L hR s side lam b hs) := by
  intro e k
  unfold spectralR spectralZ
  simp only [sumStream]
  induction s with
  | nil => simp only [PPT.total,List.foldr_nil,Semiring.mul_zero]
  | cons i s ih =>
    simp only [PPT.total,List.foldr_cons] at *
    rw [ih,Semiring.left_distrib,selected_related A L hR (hs i) (b i) e k]

include hs in
theorem spectral_start (t : Θ) :
    residual (spectralR A L hR s side lam b hs) 0 t =
      PPT.total s (fun i => b i*A.res (lam i) t) ∧
    residual (spectralZ A L hR s side lam b hs) 0 t =
      PPT.total s (fun i => A.rot (lam i) t*(b i*A.res (lam i) t)) := by
  simp only [residual,Semiring.pow_zero,Semiring.one_mul,spectralR,spectralZ,sumStream,
    ← PPT.total_add]
  constructor
  · exact congrArg (PPT.total s) (funext (fun i => (selected_start A L hR (hs i) (b i) t).1))
  · exact congrArg (PPT.total s) (funext (fun i => (selected_start A L hR (hs i) (b i) t).2))

include hs hR in
theorem spectral_parseval (M : R) (hm : ∀ N, combined N (spectrumModes L s side lam b) ≤ M) :
    L.re (mass E (fun t => PPT.total s (fun i => A.rot (lam i) t*(b i*A.res (lam i) t)))) -
      17/10*L.re (mass E (fun t => PPT.total s (fun i => b i*A.res (lam i) t))) ≤ M := by
  have ha := spectral_start A L hR s side lam b hs
  rw [← funext (fun t => (ha t).2), ← funext (fun t => (ha t).1)]
  apply parseval_upper L _ _ hR (spectral_related A L hR s side lam b hs)
  · intro e
    exact sum_decay s _ (fun i => selected_decay A L hR (hs i) (b i) e)
  · have hh : streamModes L (spectralR A L hR s side lam b hs)=spectrumModes L s side lam b := by
      funext e j
      simp only [streamModes,spectralR,sumStream,selected_coeff,spectrumModes]
    rw [hh]
    exact hm

end Phase

end
end PPT.Finite

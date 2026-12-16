import PPT.Finite.PhaseCovariance

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Finite expansion of the mixed angular energy

No finite quadrature or discretization of the angular variable is
needed. The two measured squared traces share the same matrix-entry
basis, hence their difference is a finite signed mixed form.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace PPT.Bridge.Exchange
variable {K : Type} [Field K] [Hermitian K] {I Θ : Type} {n m : Nat}

abbrev Slot (n : Nat) := Fin n × Fin n
abbrev Term (n : Nat) := Bool × Slot n × Slot n

def tagged (s : List I) := (s.map (fun i => (false,i))) ++ (s.map (fun i => (true,i)))
def grid (n : Nat) : List (Term n) := tagged ((slots n).prod (slots n)).items

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_append_real (A B : List I) (f : I → R) :
    PPT.Analytic.total (A++B) f = PPT.Analytic.total A f + PPT.Analytic.total B f := by
  induction A with
  | nil => rw [List.nil_append,PPT.Analytic.total_nil,AddCommMonoid.zero_add]
  | cons i A ih => rw [List.cons_append,PPT.Analytic.total_cons,ih,PPT.Analytic.total_cons]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_tagged (s : List I) (f : Bool × I → R) :
    PPT.Analytic.total (tagged s) f = PPT.Analytic.total s (fun i => f (false,i)+f (true,i)) := by
  rw [tagged,total_append_real,total_map,total_map,PPT.Analytic.total_add]

def channel (L : Coordinates K R) (E : Average Θ K)
    (A : Θ → Matrix n K) (j : Term n) :=
  if j.1 then -L.im (cov E (entries A) j.2) else L.re (cov E (entries A) j.2)

def leftTest (j : Term n) : Matrix n K := basisEntry j.2.1
def rightTest (j : Term n) : Matrix n K := basisEntry j.2.2

def meanSquare (L : Coordinates K R) (E : Average Θ K) (A : Θ → Matrix n K)
    (B : Matrix n K) :=
  L.re (E.eval (fun θ => sq (center (A θ) B)))

theorem mean_square_expansion (L : Coordinates K R) (hc : Complete L)
    (E : Average Θ K) (A : Θ → Matrix n K) (B : Matrix n K) :
    meanSquare L E A B = payoff L (grid n) (channel L E A) Prod.fst leftTest rightTest B := by
  unfold meanSquare payoff grid
  simp only [center_expansion A,average_expansion,L.toReadout.total_real,total_tagged]
  apply congrArg (PPT.Analytic.total _)
  funext ij
  rw [re_product]
  have hp := read_pair L hc (center (basisEntry ij.1) B) (center (basisEntry ij.2) B)
  rw [hp.1,hp.2]
  simp only [channel,leftTest,rightTest,ite_true,Bool.false_eq_true,ite_false]
  grind

/-- B is a tail direction. A and A' are the two matrix families
whose linear traces give h and h' up to a unit phase. -/
def mixedPayoff (L : Coordinates K R) (E : Average Θ K)
    (A A' : Θ → Matrix n K) (B : Matrix n K) :=
  (1/(n:R))^2*(meanSquare L E A' B - 17/10*meanSquare L E A B)

def coefficients (L : Coordinates K R) (E : Average Θ K)
    (A A' : Θ → Matrix n K) (j : Term n) :=
  (1/(n:R))^2*(channel L E A' j - 17/10*channel L E A j)

theorem mixed_expansion (L : Coordinates K R) (hc : Complete L)
    (E : Average Θ K) (A A' : Θ → Matrix n K) (B : Matrix n K) :
    mixedPayoff L E A A' B =
      payoff L (grid n) (coefficients L E A A') Prod.fst leftTest rightTest B := by
  unfold mixedPayoff
  rw [mean_square_expansion L hc,mean_square_expansion L hc]
  unfold payoff
  rw [← PPT.Analytic.total_scale,← PPT.Analytic.total_sub,← PPT.Analytic.total_scale]
  apply congrArg (PPT.Analytic.total _)
  funext j
  unfold coefficients
  grind

end Phase

end
end PPT.Finite

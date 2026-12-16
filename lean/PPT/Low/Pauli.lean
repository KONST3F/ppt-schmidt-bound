import PPT.Low.BellCore
import PPT.Trace

/-!
Coordinate algebra for the two-qubit local-filter normal form.
No theorem asserting existence of the optimizing filters or rotations
is used by these identities.
-/

namespace PPT.Low
open Lean.Grind
open PPT.Trace
variable {K : Type} [Field K]

private theorem fin4_cases (j : Fin 4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega

def pauli (z : K) (j : Fin 4) (a c : Bool) : K :=
  if j=0 then (if a=c then 1 else 0)
  else if j=1 then (if a=c then 0 else 1)
  else if j=2 then (if a=c then 0 else if a then z else -z)
  else (if a=c then if a then -1 else 1 else 0)

def pauliRead (z : K) (j : Fin 4) (T : Bool → Bool → K) : K :=
  if j=0 then T false false+T true true
  else if j=1 then T false true+T true false
  else if j=2 then z*(T false true-T true false)
  else T false false-T true true

private theorem pauli_sum (f : Fin 4 → K) : total (List.finRange 4) f =
    f 0 + (f 1 + (f 2 + (f 3 + 0))) := rfl

theorem pauli_synthesis (z : K) (hz : z*z=(-1:K)) (T : Bool → Bool → K) (a c : Bool) :
    total (List.finRange 4) (fun j => pauli z j a c * pauliRead z j T) = 2*T a c := by
  rw [pauli_sum]
  cases a <;> cases c <;> simp [pauli,pauliRead] <;> grind

theorem pauli_read_add (z : K) (j : Fin 4) (T S : Bool → Bool → K) :
    pauliRead z j (fun a c => T a c+S a c) = pauliRead z j T+pauliRead z j S := by
  rcases fin4_cases j with rfl|rfl|rfl|rfl <;> simp [pauliRead] <;> grind

def correlation (z : K) (ρ : State Bool Bool K) (j k : Fin 4) : K :=
  pauliRead z k (fun b d => pauliRead z j (fun a c => ρ (a,b) (c,d)))

theorem two_qubit_synthesis (z : K) (hz : z*z=(-1:K)) (ρ : State Bool Bool K)
    (a b c d : Bool) :
    total (List.finRange 4) (fun j => total (List.finRange 4) (fun k =>
      pauli z j a c * (pauli z k b d * correlation z ρ j k))) = 4*ρ (a,b) (c,d) := by
  have H (j : Fin 4) : total (List.finRange 4)
      (fun k => pauli z j a c * (pauli z k b d * correlation z ρ j k)) =
      2*(pauli z j a c * pauliRead z j (fun a c => ρ (a,b) (c,d))) := by
    rw [total_left]
    have h := pauli_synthesis z hz (fun b d => pauliRead z j (fun a c => ρ (a,b) (c,d))) b d
    unfold correlation
    rw [h]
    grind
  simp only [H,total_left,pauli_synthesis z hz]
  grind

/-- Direct marginal on the first qubit before any normalization. -/
def marginalA (ρ : State Bool Bool K) (a c : Bool) : K := ρ (a,false) (c,false)+ρ (a,true) (c,true)

/-- Direct marginal on the second qubit before any normalization. -/
def marginalB (ρ : State Bool Bool K) (b d : Bool) : K := ρ (false,b) (false,d)+ρ (true,b) (true,d)

def scalarMarginal (x : K) (a c : Bool) : K := if a=c then x else 0

theorem corr_a (z : K) (ρ : State Bool Bool K) (j : Fin 4) :
    correlation z ρ j 0 = pauliRead z j (marginalA ρ) := by
  unfold correlation
  change pauliRead z j (fun a c => ρ (a,false) (c,false)) +
    pauliRead z j (fun a c => ρ (a,true) (c,true)) = _
  rw [← pauli_read_add]
  rfl

theorem corr_b (z : K) (ρ : State Bool Bool K) (k : Fin 4) :
    correlation z ρ 0 k = pauliRead z k (marginalB ρ) := rfl

theorem read_scalar (z t : K) (j : Fin 4) (hj : j≠0) :
    pauliRead z j (scalarMarginal t) = 0 := by
  rcases fin4_cases j with rfl|rfl|rfl|rfl
  · exact False.elim (hj rfl)
  all_goals simp [pauliRead,scalarMarginal] <;> grind

theorem locally_balanced (z : K) {ρ : State Bool Bool K} {u v : K}
    (ha : marginalA ρ = scalarMarginal u) (hb : marginalB ρ = scalarMarginal v) :
    (∀ j : Fin 4, j≠0 → correlation z ρ j 0=0) ∧ (∀ j : Fin 4, j≠0 → correlation z ρ 0 j=0) := by
  constructor <;> intro j hj
  · rw [corr_a,ha,read_scalar z u j hj]
  · rw [corr_b,hb,read_scalar z v j hj]

variable [Hermitian K]

theorem bar_pauli_read (z : K) (hz : bar z= -z) (j : Fin 4) (T : Bool → Bool → K) :
    bar (pauliRead z j T) = pauliRead z j (adj T) := by
  rcases fin4_cases j with rfl|rfl|rfl|rfl <;>
    simp [pauliRead,adj,Hermitian.bar_add,Hermitian.bar_mul,bar_sub,hz] <;> grind

theorem real_correlations (z : K) (hz : bar z= -z)
    {ρ : State Bool Bool K} (h : Positive ρ) (j k : Fin 4) :
    bar (correlation z ρ j k) = correlation z ρ j k := by
  obtain ⟨I,F,X,hX⟩ := h
  have herm (p q : Pair2) : bar (ρ q p) = ρ p q := by rw [← hX,ip_bar,hX]
  unfold correlation
  rw [bar_pauli_read z hz]
  congr 1
  funext b d
  unfold adj
  rw [bar_pauli_read z hz]
  congr 1
  funext a c
  exact herm (a,b) (c,d)

private theorem correlation_diagonal_raw (S : BellScalars K) (ρ : State Bool Bool K)
    (h : ∀ j k : Fin 4, j≠k → correlation S.imaginary ρ j k=0)
    (a b c d : Bool) :
    4*ρ (a,b) (c,d) =
      let v := fun j => correlation S.imaginary ρ j j
      bell (v 0+v 3) (v 0-v 3) (v 1-v 2) (v 1+v 2) (a,b) (c,d) := by
  have hx := (two_qubit_synthesis S.imaginary S.sq_imaginary ρ a b c d).symm
  rw [pauli_sum,pauli_sum,pauli_sum,pauli_sum,pauli_sum] at hx
  have e01 := h 0 1 (by decide)
  have e02 := h 0 2 (by decide)
  have e03 := h 0 3 (by decide)
  have e10 := h 1 0 (by decide)
  have e12 := h 1 2 (by decide)
  have e13 := h 1 3 (by decide)
  have e20 := h 2 0 (by decide)
  have e21 := h 2 1 (by decide)
  have e23 := h 2 3 (by decide)
  have e30 := h 3 0 (by decide)
  have e31 := h 3 1 (by decide)
  have e32 := h 3 2 (by decide)
  rw [e01,e02,e03,e10,e12,e13,e20,e21,e23,e30,e31,e32] at hx
  have sq := S.sq_imaginary
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [pauli] at hx <;>
    simp [bell] <;> grind

variable [IsCharP K 0]

/-- Diagonal Pauli correlations give exactly the Bell-diagonal matrix
expected by the constructive separability criterion. -/
theorem bell_from_diagonal (S : BellScalars K) {ρ : State Bool Bool K}
    (hp : Positive ρ) (h : ∀ j k : Fin 4, j≠k → correlation S.imaginary ρ j k=0) :
    ∃ a d x y : K, bar x=x ∧ bar y=y ∧ ρ=bell a d x y := by
  let v := fun j => correlation S.imaginary ρ j j
  have vv (j : Fin 4) : bar (v j)=v j :=
    real_correlations _ S.bar_imaginary hp j j
  have four : (4:K)≠0 := by grind
  have bar4 : bar (4:K)=4 := by
    have e : (4:K)=(2:K)+(2:K) := by grind
    have f : (2:K)=(1:K)+1 := by grind
    rw [e,f,Hermitian.bar_add,Hermitian.bar_add,Hermitian.bar_one]
  refine ⟨(v 0+v 3)/4,(v 0-v 3)/4,(v 1-v 2)/4,(v 1+v 2)/4,
    ?_,?_,?_⟩
  · rw [PPT.Rational.bar_div,bar4,bar_sub,vv,vv]
  · rw [PPT.Rational.bar_div,bar4,Hermitian.bar_add,vv,vv]
  · funext p q
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    have e := correlation_diagonal_raw S ρ h a b c d
    change 4*ρ (a,b) (c,d)=bell (v 0+v 3) (v 0-v 3) (v 1-v 2) (v 1+v 2) (a,b) (c,d) at e
    unfold bell at *
    split at e <;> split at e <;> simp_all <;> grind

theorem separable_of_diagonal_correlation (S : BellScalars K) {ρ : State Bool Bool K}
    (hp : IsPPT ρ) (h : ∀ j k : Fin 4, j≠k → correlation S.imaginary ρ j k=0) :
    Separable ρ := by
  obtain ⟨a,d,x,y,hx,hy,e⟩ := bell_from_diagonal S hp.1 h
  rw [e] at hp ⊢
  exact bell_ppt_separable S hx hy hp

/-- The final algebraic step of the LoMM route. It does not assert that
such reversible local maps have been constructed for every input. -/
theorem separable_rank_via_filtered_correlations (S : BellScalars K) {ρ : State Bool Bool K}
    (hp : IsPPT ρ) (H L G J : Bool → Bool → K)
    (inverse : localMap Frame.bool Frame.bool G J (localMap Frame.bool Frame.bool H L ρ)=ρ)
    (h : ∀ j k : Fin 4, j≠k → correlation S.imaginary
      (localMap Frame.bool Frame.bool H L ρ) j k=0) : SchmidtLE 1 ρ := by
  have filt := local_ppt Frame.bool Frame.bool H L hp
  have sep := separable_of_diagonal_correlation S filt h
  rw [← inverse]
  exact local_schmidt Frame.bool Frame.bool G J (sep_schmidt sep)

end PPT.Low

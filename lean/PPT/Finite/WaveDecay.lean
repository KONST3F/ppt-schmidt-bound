import PPT.Finite.WaveStream

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
# Decay on a threefold subsequence

The elementary inequality (1−r) k r^k ≤ 1 controls the square of a
linear polynomial times r^(3k), uniformly after multiplication by k.
No completeness or infinite summation theorem is needed.
-/
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}

theorem weighted_geometric {r : R} (h0 : 0 ≤ r) (hr : r < 1) (k : Nat) :
    (1-r)*(k:R)*r^k ≤ 1-r^k := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.natCast_zero]; grind
  | succ k ih =>
    rw [Semiring.pow_succ,Semiring.natCast_succ]
    have hn := (mode_power h0 (le_refl r) k).1
    have hh := mul_nonneg (show 0 ≤ 1-r by grind)
      (mul_nonneg (natCast_nonneg (R := R) (a := k)) hn)
    have hm := mul_nonneg (show 0 ≤ 1-r by grind)
      (mul_nonneg (show 0 ≤ 1-r by grind) hn)
    have := mul_nonneg (show 0 ≤ 1-r by grind) hh
    grind

theorem cube_upper {a b : R} (h0 : 0 ≤ a) (ha : a ≤ b) : a^3 ≤ b^3 := by
  rw [show (3:Nat)=2+1 by rfl,Semiring.pow_succ,Semiring.pow_succ]
  have := mul_le_mul_of_nonneg_right (le_sq h0 ha) h0
  have := mul_le_mul_of_nonneg_left ha (sq_nonneg (a := b))
  grind

theorem triple_bounds {r : R} (h0 : 0 ≤ r) (hr : r < 1) (k : Nat) :
    (k:R)*r^(k+k+k) ≤ 1/(1-r) ∧
    (k:R)*r^(k+k+k)*(↑(k+k+k):R)^2 ≤ 9/(1-r)^3 := by
  have h := weighted_geometric h0 hr k
  have hn := natCast_nonneg (R := R) (a := k)
  have hc : 0 < 1-r := by grind
  have hp := mode_power h0 (show r ≤ 1 by grind) k
  have h1 : (1:R)^k=1 := by
    clear h hn hp
    induction k with
    | zero => rw [Semiring.pow_zero]
    | succ k ih => rw [Semiring.pow_succ,ih,Semiring.one_mul]
  have hrk : r^k ≤ 1 := by rw [← h1]; exact hp.2
  have h3 := cube_upper (mul_nonneg (mul_nonneg (show 0≤1-r by grind) hn) hp.1)
    (show (1-r)*(k:R)*r^k ≤ 1 by have := hp.1; grind)
  have hp3 : 0 < (1-r)^3 := by
    rw [show (3:Nat)=2+1 by rfl,Semiring.pow_succ,Semiring.pow_two]
    exact mul_pos (mul_pos hc hc) hc
  constructor
  · rw [le_div hc,Semiring.pow_add,Semiring.pow_add]
    have hsq := le_sq hp.1 hrk
    have := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (mul_nonneg (show 0≤1-r by grind) hn) hp.1)
    have := hp.1
    grind
  · rw [le_div hp3,Semiring.pow_add,Semiring.pow_add,Semiring.natCast_add,Semiring.natCast_add]
    grind

def Decays (L : Readout K R) (E : Average Θ K) (f : Nat → Θ → K) : Prop :=
  ∃ C : R, ∀ k : Nat, (k:R)*L.re (mass E (f (k+k+k))) ≤ C

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass_factor (L : Readout K R) (a : K) (f : Θ → K) :
    L.re (mass E (fun t => a*f t)) = L.re (sq a)*L.re (mass E f) := by
  unfold mass
  simp only [sq_mul,E.scale,L.real_mul _ _ (Squares.norm _).real]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem magnitude_power (L : Readout K R) (a : K) (k : Nat) :
    L.re (sq (a^k)) = L.re (sq a)^k := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero,sq,Hermitian.bar_one,Semiring.one_mul,L.one]
  | succ k ih => rw [Semiring.pow_succ,Semiring.pow_succ,L.sq_product,ih]

theorem mass_twice (M : TestMean E) (L : Readout K R) {f g : Θ → K}
    (hf : M.regular f) (hg : M.regular g) :
    L.re (mass E (fun t => f t+g t)) ≤ 2*L.re (mass E f)+2*L.re (mass E g) := by
  have hi := M.mass_nn L (M.sub hf hg)
  have he := polarized (E := E) f g 1 1 Hermitian.bar_one Hermitian.bar_one
  simp only [Semiring.one_mul] at he
  rw [he,L.sub,L.add] at hi
  rw [mass_add,L.add,L.add]
  grind


variable {L : Readout K R} {A : Angles E}

theorem Decays.add (M : TestMean E) {f g : Nat → Θ → K}
    (hf : ∀ k, M.regular (f k)) (hg : ∀ k, M.regular (g k))
    (h : Decays L E f) (h' : Decays L E g) :
    Decays L E (fun k t => f k t+g k t) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨2*C+2*D,fun k => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (mass_twice M L (hf (k+k+k)) (hg (k+k+k)))
    (natCast_nonneg (R := R) (a := k))
  have := hC k
  have := hD k
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Decays.unit {f : Nat → Θ → K} (h : Decays L E f)
    (w : Θ → K) (hw : ∀ t, sq (w t)=1) :
    Decays L E (fun k t => w t^k*f k t) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun k => ?_⟩
  rw [mass_unit (fun t => w t^(k+k+k)) (f (k+k+k)) (fun t => unit_power (hw t) _)]
  exact hC k

theorem residual_decay (F : ∀ e : Bool, Stream A e)
    (h : ∀ e, Decays L E (F e).rem) : Decays L E (residual F) :=
  Decays.add A.toTestMean
    (fun k => A.mul (A.toTestMean.power (A.regular_w false) k) ((F false).regular k))
    (fun k => A.mul (A.toTestMean.power (A.regular_w true) k) ((F true).regular k))
    ((h false).unit _ (A.unit_w _)) ((h true).unit _ (A.unit_w _))

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem empty_decay (L : Readout K R) (A : Angles E) (e : Bool) :
    Decays L E (emptyStream A e).rem := by
  refine ⟨0,fun k => ?_⟩
  simp only [emptyStream,mass,sq,Semiring.zero_mul,E.zero,L.zero,Semiring.mul_zero]
  exact le_refl _

theorem sum_decay {I : Type} {e : Bool} (s : List I) (f : I → Stream A e)
    (h : ∀ i, Decays L E (f i).rem) : Decays L E (sumStream s f).rem := by
  induction s with
  | nil => exact empty_decay L A e
  | cons i s ih =>
    exact Decays.add A.toTestMean (f i).regular (sumStream s f).regular (h i) ih

theorem decays_geometric (M : TestMean E) (p : K) (hp : L.re (sq p)<1)
    (f g : Θ → K) (hf : M.regular f) (hg : M.regular g) :
    Decays L E (fun k t => p^k*(f t+(k:K)*g t)) := by
  let r := L.re (sq p)
  let x := L.re (mass E f)
  let y := L.re (mass E g)
  have h0 : 0 ≤ r := L.pos _ (Hermitian.cone_norm _)
  have hx : 0 ≤ x := M.mass_nn L hf
  have hy : 0 ≤ y := M.mass_nn L hg
  refine ⟨2*(1/(1-r))*x + 2*(9/(1-r)^3)*y,fun k => ?_⟩
  let j := k+k+k
  have hK : L.re (sq (j:K))=(j:R)^2 := by
    rw [sq,(Squares.natural _).real,L.real_mul _ _ (Squares.natural _).real,L.natural]
    grind
  have hb := mass_twice M L hf (M.mul (M.regular_const (j:K)) hg)
  rw [mass_factor,hK] at hb
  obtain ⟨h₁,h₂⟩ := triple_bounds h0 hp k
  have h₃ := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (natCast_nonneg (R := R) (a := k)) (mode_power h0 (le_refl r) j).1)
  have hu := mul_le_mul_of_nonneg_right h₁ hx
  have hv := mul_le_mul_of_nonneg_right h₂ hy
  rw [mass_factor,magnitude_power]
  unfold x y r j at *
  grind

end Phase

end
end PPT.Finite

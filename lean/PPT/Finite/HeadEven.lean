import PPT.Finite.HeadEigen

namespace PPT.Finite
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 3000000
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
namespace Phase
open PPT.Analytic PPT.Inertia PPT.Singular PPT.Trace
open PPT.Bridge.Exchange PPT.Bridge.Harmonics TestMean
variable {K : Type} [Field K] [Hermitian K] {Θ : Type} {E : Average Θ K}

variable (A : Angles E) {e b : Bool}

def evenRemainder (F : Stream A e) (j : Nat) (t : Θ) :=
  A.w e t^j*(A.u e t*F.rem j t)

theorem even_shift (F : Stream A e) (j : Nat) (t : Θ) :
    evenRemainder A F j t =
      A.w e t^(j+1)*F.coeff j+evenRemainder A F (j+1) t := by
  unfold evenRemainder
  rw [F.shift j t,Semiring.pow_succ]
  unfold Angles.w
  grind

theorem even_regular (F : Stream A e) (j : Nat) :
    A.regular (evenRemainder A F j) :=
  A.mul (A.toTestMean.power (A.regular_w e) j) (A.mul (A.regular_u e) (F.regular j))

theorem even_extract (F : Stream A e) (G : Stream A b) (he : e≠b) (j k : Nat) :
    mass E (fun t => evenRemainder A F j t+evenRemainder A G k t) =
       sq (F.coeff j) + mass E (fun t => evenRemainder A F (j+1) t+evenRemainder A G k t) := by
  let u := fun t => A.w e t^(j+1)
  let r := fun t => evenRemainder A F (j+1) t+evenRemainder A G k t
  have hw (t : Θ) : bar (A.w e t)=A.w b t := by
    unfold Angles.w
    rw [bar_pow,A.opposite he]
  have hi (t : Θ) : bar (u t)*evenRemainder A F (j+1) t = A.u e t*F.rem (j+1) t := by
    have hu := unit_power (A.unit_w e t) (j+1)
    unfold sq at hu
    unfold u evenRemainder
    grind
  have hj (t : Θ) : bar (u t)*evenRemainder A G k t = A.w b t^(j+1+k)*(A.u b t*G.rem k t) := by
    unfold u evenRemainder
    rw [bar_pow,hw,Semiring.pow_add (A.w b t) (j+1) k,Semiring.mul_assoc]
  have h0 : E.eval (fun t=>bar (u t)*r t)=0 := by
    simp only [r,Semiring.left_distrib,hi,hj,E.add,F.silent _ |>.mean,AddCommMonoid.zero_add]
    exact G.silent k (j+1+k)
  have ho : (fun t=>evenRemainder A F j t+evenRemainder A G k t) =
      fun t=>u t*F.coeff j+r t := by
    funext t
    rw [even_shift A F]
    unfold r u
    grind
  rw [ho]
  exact split_projection A.toTestMean u r (A.toTestMean.power (A.regular_w e) _)
    (A.add (even_regular A F _) (even_regular A G _)) (fun t => unit_power (A.unit_w e t) _) h0 _

def bothEven (F : ∀ b : Bool, Stream A b) (j : Nat) (t : Θ) :=
  evenRemainder A (F false) j t+evenRemainder A (F true) j t

theorem both_even_step (F : ∀ b : Bool, Stream A b) (j : Nat) :
    mass E (bothEven A F j)=powerAt F j+mass E (bothEven A F (j+1)) := by
  have l := even_extract A (F false) (F true) (by decide) j j
  have r := even_extract A (F true) (F false) (by decide) j (j+1)
  unfold bothEven powerAt
  rw [l,show (fun t=>evenRemainder A (F false) (j+1) t+evenRemainder A (F true) j t) =
      (fun t=>evenRemainder A (F true) j t+evenRemainder A (F false) (j+1) t) from
        funext (fun t=> AddCommMonoid.add_comm _ _),r,
      show (fun t=>evenRemainder A (F true) (j+1) t+evenRemainder A (F false) (j+1) t) =
      (fun t=>evenRemainder A (F false) (j+1) t+evenRemainder A (F true) (j+1) t) from
        funext (fun t=> AddCommMonoid.add_comm _ _)]
  grind

theorem both_even_decay (L : Readout K R) (F : ∀ b : Bool, Stream A b)
    (h : ∀ b, Decays L E (F b).rem) : Decays L E (bothEven A F) := by
  have he (b : Bool) : Decays L E (evenRemainder A (F b)) := by
    obtain ⟨C,hC⟩ := h b
    refine ⟨C,fun k => ?_⟩
    unfold evenRemainder
    rw [mass_unit _ _ (fun t => unit_power (A.unit_w b t) _),mass_unit _ _ (A.unit_u b)]
    exact hC k
  exact Decays.add A.toTestMean (even_regular A (F false)) (even_regular A (F true)) (he false) (he true)

variable (L : Readout K R) (F G : ∀ b : Bool, Stream A b)
def bothEnergy (a : R) (j : Nat) :=
  L.re (mass E (bothEven A G j)) - a*L.re (mass E (bothEven A F j))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem both_head_step (h : ∀ b, headRelated (F b) (G b)) (a : R) (j : Nat) :
    bothEnergy A L F G a j =
       headWeight a j*L.re (sq ((F false).coeff j)) + headWeight a j*L.re (sq ((F true).coeff j)) +
         bothEnergy A L F G a (j+1) := by
  unfold bothEnergy headWeight
  rw [both_even_step A G,both_even_step A F,L.add,L.add]
  simp only [powerAt,L.add]
  rw [h false j,h true j,L.sq_product,L.sq_product,headFreq_square,headFreq_square]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem both_head_split (h : ∀ b, headRelated (F b) (G b)) (a : R) (N : Nat) :
    bothEnergy A L F G a 0 =
      headPartial L (F false) a N+headPartial L (F true) a N+bothEnergy A L F G a N := by
  induction N with
  | zero => simp only [headPartial,List.range_zero,PPT.Analytic.total_nil,AddCommMonoid.zero_add]
  | succ N ih => rw [ih,both_head_step A L F G h a N,head_partial_step L,head_partial_step L]; grind

theorem both_head_le (hR : Arch R) (h : ∀ b, headRelated (F b) (G b)) {a M : R} (ha : 0 ≤ a)
    (hG : ∀ e, Decays L E (G e).rem)
    (hm : ∀ N, headPartial L (F false) a N + headPartial L (F true) a N ≤ M) :
    bothEnergy A L F G a 0≤M := by
  obtain ⟨C,hC⟩ := both_even_decay A L G hG
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,hk⟩ := hR _ C (show 0<bothEnergy A L F G a 0-M by grind)
  let N := k+k+k
  have hh := both_head_split A L F G h a N
  have hu := A.toTestMean.mass_nn L (A.add (even_regular A (F false) N) (even_regular A (F true) N))
  have hnum := mul_nonneg ha hu
  have hm' := hm N
  have h0 : bothEnergy A L F G a 0-M ≤ L.re (mass E (bothEven A G N)) := by
    rw [hh]
    unfold bothEnergy
    change 0 ≤ a*L.re (mass E (bothEven A F N)) at hnum
    grind
  have hp := mul_le_mul_of_nonneg_left h0 (natCast_nonneg (R:=R) (a:=k))
  have hC' := hC k
  change (k:R)*L.re (mass E (bothEven A G N)) ≤ C at hC'
  grind

end Phase

end
end PPT.Finite

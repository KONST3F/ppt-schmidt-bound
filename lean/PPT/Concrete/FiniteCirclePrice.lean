import PPT.Concrete.FiniteMixedPairs

/-!
# Normalizing the circle mixed estimate

The unnormalized squared trace cost is scaled by n⁻². Its tangent
coefficient at n/(n−2) therefore becomes exactly the finite certificate's
exponent n−2. The subtraction is preserved.
-/

namespace PPT.Concrete
open PPT.Finite PPT.Finite.Phase PPT.Inertia
noncomputable section
variable {n : Nat}
namespace NormalizedPencil

theorem price_as_circle {n : Nat} (hd : 6≤n) (Q : ℝ) :
    price n Q = (1/(n:ℝ))^2*((n:ℝ)-2)^2*(((n:ℝ)/((n:ℝ)-2))^n*Q-1) := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn' : (0:ℝ)<(n:ℝ)-2 := by
    have hh : (6:ℝ)≤n := by exact_mod_cast hd
    linarith
  have hnn : n = (n-2)+2 := by omega
  have hpow : (((n:ℝ)/((n:ℝ)-2))^n) =
      ((n:ℝ)/((n:ℝ)-2))^(n-2)*((n:ℝ)/((n:ℝ)-2))^2 := by
    conv => lhs; arg 2; rw [hnn]
    rw [pow_add]
  rw [hpow]
  unfold price
  field_simp [hn.ne',hn'.ne']

theorem normalized_circle_price (P : NormalizedPencil n) (hd : 6≤n) :
    let H := P.balanced hd
    let r := |P.meanLeading.im|
    let δ := defect H.coord (H.Y 0)
    let M := (rootMoment H.α)^2
    let s := Real.sqrt H.α
    P.nativeMixedPrice hd =
      (1/(n:ℝ))^2*((n:ℝ)-2)^2 *
        ((((n:ℝ)/((n:ℝ)-2))^n) *
          (Real.sqrt (M*(1+11*r^2)) +
            (1+(14:ℝ)/5*r)*(2*‖P.meanLeading‖*Real.sqrt (1/s)+(11/10:ℝ)*δ*Real.sqrt M)^2/
            ((n:ℝ)-2)) - 1) := by
  let H := P.balanced hd
  let δ := defect H.coord (H.Y 0)
  let r := |P.meanLeading.im|
  let s := Real.sqrt H.α
  let M := (rootMoment H.α)^2
  have hα : 0<H.α := P.alpha_pos hd
  have hs : 0<s := Real.sqrt_pos.mpr hα
  have hM : M = moment H.α s := by
    unfold M rootMoment
    change (Real.sqrt (moment H.α s))^2=_
    unfold moment
    exact Real.sq_sqrt (by positivity)
  have hD : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hX : Real.sqrt (1/s) = 1/Real.sqrt s := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  have hZ : 2*(‖P.meanLeading‖*(n:ℝ))/(n:ℝ)/Real.sqrt s =
      2*‖P.meanLeading‖*Real.sqrt (1/s) := by rw [hX]; field_simp
  change price n (majorJ (n:ℝ) r (moment H.α s) δ (‖P.meanLeading‖*(n:ℝ)) (Real.sqrt s)) = _
  rw [price_as_circle hd]
  unfold majorJ
  change (1/(n:ℝ))^2*((n:ℝ)-2)^2 *
      ((((n:ℝ)/((n:ℝ)-2))^n) *
        (Real.sqrt (moment H.α s*(1+11*r*r)) +
          (1+(14:ℝ)/5*r)*((11/10:ℝ)*δ*Real.sqrt (moment H.α s)+
            2*(‖P.meanLeading‖*(n:ℝ))/(n:ℝ)/Real.sqrt s)^2/((n:ℝ)-2)) - 1) = _
  rw [hZ,← hM,pow_two r,add_comm ((11/10:ℝ)*δ*Real.sqrt M)]
  have he : 11*r*r=11*(r*r) := by ring
  rw [he]

theorem pair_score_from_circle (P : NormalizedPencil n) (hd : 6≤n) (i : Fin (P.m+1))
    (h : let H := P.balanced hd
       let r := |P.meanLeading.im|
       let δ := defect H.coord (H.Y 0)
       let M := (rootMoment H.α)^2
       let s := Real.sqrt H.α
       avgReal (fun t=>Complex.normSq (P.nativeMixedPair hd i t)) ≤
         ((n:ℝ)-2)^2 * ((((n:ℝ)/((n:ℝ)-2))^n) *
           (Real.sqrt (M*(1+11*r^2)) +
             (1+(14:ℝ)/5*r)*(2*‖P.meanLeading‖*Real.sqrt (1/s)+(11/10:ℝ)*δ*Real.sqrt M)^2/
             ((n:ℝ)-2)) - 1)) :
    P.nativePairScore hd i ≤ P.nativeMixedPrice hd := by
  rw [normalized_circle_price]
  unfold nativePairScore
  convert mul_le_mul_of_nonneg_left h (sq_nonneg (1/(n:ℝ))) using 1
  simp only [← _root_.mul_assoc]


end NormalizedPencil
end
end PPT.Concrete

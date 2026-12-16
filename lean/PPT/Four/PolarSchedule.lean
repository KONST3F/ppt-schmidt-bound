import PPT.Four.PolarScheduleCore
import PPT.Four.AngularContradiction

/-! The exact eight weight connections for the polar incidence zero proof. -/
namespace PPT.Four.PolarSchedule

open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.PhaseConnection
open PPT.Four.AngularCoordinates PPT.Four.PolarForms
open PPT.Four.AngularWedgeEvaluation PPT.Four.AngularContradiction
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

private theorem map_connection_false {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (a b c : G) (A B C : H) (ha : f a=A) (hb : f b=B) (hc : f c=C) :
    f (-a+b+c) = -A+B+C := by rw [map_add,map_add,map_neg,ha,hb,hc]

private theorem map_connection_true {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (a b c : G) (A B C : H) (ha : f a=A) (hb : f b=B) (hc : f c=C) :
    f (a-b+c) = A-B+C := by rw [map_add,map_sub,ha,hb,hc]

theorem evalD_false (x : E) :
    evalAt E L x (D (connectionBool false)) = -omegaBoxL x+omegaBoxM x+omegaBoxR x := by
  obtain ⟨ha,hb,hc⟩ := evalD_theta_boxes x
  let f := (evalAt E L x).toRingHom.toAddMonoidHom.comp (D (n:=18)).toAddMonoidHom
  have h := map_connection_false f θL θM θR (omegaBoxL x) (omegaBoxM x) (omegaBoxR x) ha hb hc
  change f (connectionBool false) = _
  rw [connectionBool_false]
  exact h

theorem evalD_true (x : E) :
    evalAt E L x (D (connectionBool true)) = omegaBoxL x-omegaBoxM x+omegaBoxR x := by
  obtain ⟨ha,hb,hc⟩ := evalD_theta_boxes x
  let f := (evalAt E L x).toRingHom.toAddMonoidHom.comp (D (n:=18)).toAddMonoidHom
  have h := map_connection_true f θL θM θR (omegaBoxL x) (omegaBoxM x) (omegaBoxR x) ha hb hc
  change f (connectionBool true) = _
  rw [connectionBool_true]
  exact h

def raw (corr : Bool × QB → A) : A := θL * θM * θR * ((steps corr).map Prod.fst).prod

private theorem map_three_replicate_prod {C F : Type*} [Ring C] [Ring F] (f : C →+* F)
    (a b c d e : C) (A B C' D' E' : F)
    (S : List C) (hS : S = List.replicate 4 d ++ List.replicate 4 e)
    (A1 : f a=A) (A2 : f b=B) (A3 : f c=C') (A4 : f d=D') (A5 : f e=E') :
    f (a*b*c*S.prod) = A*B*C'*(D'^4*E'^4) := by
  rw [hS]
  simp only [List.prod_append,List.prod_replicate,map_mul,map_pow,A1,A2,A3,A4,A5]

/-- Pointwise agreement with the model, solved without expanding the
coefficient expressions underneath the algebra homomorphism. -/
theorem eval_raw_eq_weightedBox (corr : Bool × QB → A) (x : E) :
    evalAt E L x (raw corr) = weightedBox x := by
  obtain ⟨ha,hb,hc⟩ := eval_theta_boxes x
  let f := (evalAt E L x).toRingHom
  have A1 : f θL = thetaBoxL x := ha
  have A2 : f θM = thetaBoxM x := hb
  have A3 : f θR = thetaBoxR x := hc
  have A4 : f (D (connectionBool false)) = -omegaBoxL x+omegaBoxM x+omegaBoxR x := evalD_false x
  have A5 : f (D (connectionBool true)) = omegaBoxL x-omegaBoxM x+omegaBoxR x := evalD_true x
  change f (θL*θM*θR*((steps corr).map Prod.fst).prod) =
    thetaBoxL x * thetaBoxM x * thetaBoxR x *
    ((-omegaBoxL x+omegaBoxM x+omegaBoxR x)^4*(omegaBoxL x-omegaBoxM x+omegaBoxR x)^4)
  exact map_three_replicate_prod f θL θM θR (D (connectionBool false)) (D (connectionBool true))
      _ _ _ _ _ _ (steps_first corr) A1 A2 A3 A4 A5

theorem scalar_raw_eq (corr : Bool × QB → A) (x : E) :
    (scalarTop (raw corr)).val x = scalarBox (weightedBox x) :=
  scalar_value_of_eval (raw corr) x (weightedBox x) (eval_raw_eq_weightedBox corr x)

theorem actual_positive (corr : Bool × QB → A) :
    0 < ∫ x in Set.Icc lower upper, (scalarTop (raw corr)).val x :=
  lt_of_lt_of_eq integrated_model_strictly_positive
    (MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => scalar_raw_eq corr x)).symm

end
end PPT.Four.PolarSchedule

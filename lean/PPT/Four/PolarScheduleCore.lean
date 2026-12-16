import PPT.Four.PolarForms
import PPT.Four.PolarIncidence

/-! The exact eight weight connections for the polar incidence zero proof. -/
namespace PPT.Four.PolarSchedule

open PPT.Four.SmoothExterior PPT.Four.ExteriorFTC PPT.Four.PhaseConnection
open PPT.Four.AngularCoordinates PPT.Four.PolarForms
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

def connectionBool (b : Bool) : A :=
  if b then θL - θM + θR else -θL + θM + θR

@[simp] theorem connectionBool_false : connectionBool false = -θL + θM + θR := rfl
@[simp] theorem connectionBool_true : connectionBool true = θL - θM + θR := rfl

def connection (e : Bool × QB) : A := connectionBool e.1

def namesB : List QB := [none,some 0,some 1,some 2]

def entries : List (Bool × QB) :=
  namesB.map (fun q => (false,q)) ++ namesB.map (fun q => (true,q))

theorem mem_entries (e : Bool × QB) : e ∈ entries := by
  obtain ⟨b,w⟩ := e
  cases b <;> cases w with
  | none => decide
  | some i => fin_cases i <;> decide

/-- Only the 8 bare curvatures matter for positivity; corrections are given
by the separate local phase-patch construction. -/
def steps (corr : Bool × QB → A) : List (A × A) :=
  entries.map (fun e => (D (connection e),corr e))

theorem steps_length (corr : Bool × QB → A) : (steps corr).length = 8 := rfl

theorem steps_first (corr : Bool × QB → A) :
    (steps corr).map Prod.fst =
      List.replicate 4 (D (connectionBool false)) ++ List.replicate 4 (D (connectionBool true)) := rfl

theorem steps_mem (corr : Bool × QB → A) (q : A × A) (h : q ∈ steps corr) :
    ∃ e : Bool × QB, q = (D (connection e),corr e) := by
  obtain ⟨e,_,h⟩ := List.mem_map.mp h
  exact ⟨e,h.symm⟩

private theorem negative_false {G : Type*} [AddCommGroup G] (a b c : G) :
    -(-a)+(-b)+(-c) = -(-a+b+c) := by abel

private theorem negative_true {G : Type*} [AddCommGroup G] (a b c : G) :
    -a-(-b)+(-c) = -(a-b+c) := by abel

end
end PPT.Four.PolarSchedule

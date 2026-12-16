import PPT.Finite.Roots

/-!
Numerical side of the finite certificate.  A leaf names just one successful
test.  Its endpoints and all arithmetic are recomputed, not supplied by the
certificate.  The correspondence of the scalar tests with necessary
conditions on a matrix pencil is an analytic argument in the article.
-/

namespace PPT.Finite

/-- Endpoints for beta, delta and x, in that order. -/
structure Box where
  b0 : Rat
  b1 : Rat
  d0 : Rat
  q : Rat
  x0 : Rat
  x1 : Rat
  deriving Repr

def initial (d v : Nat) : Box :=
  ⟨0, 1 / ((d : Rat) - 1), 0, 1 - 1 / (3 * (d : Rat)), 0,
    if v = 0 then 1 else (d : Rat)⟩

/-- The constant B with the denominator rounded down. -/
def diskB (a : Rat) : Rat :=
  max (204 / 1000) (1 / (4 * a * (1 + lo ((1 - a) / 2))^2))

/-- The multiplied form of the disk estimate, with no division by beta.
    The input w bounds the weighted sum of squared center offsets. -/
def disk (d q b1 room a rho off w : Rat) (limit : Option Rat) : Bool :=
  let U := (hi (rho + off*off) + off)^2
  let z := (2 + U - 2*a) / (2 + U + 2*a)
  let z := match limit with
    | none => z
    | some L => min z (diskB a * L + U*U/16)
  let den := 1 - U / (2 + U + 2*a)
  let out := (73/10 + 87/10*z) / (1 - z) *
    ((diskB a * (q + d*rho) + d*U*rho/16) / den)^2
  decide (0 < rho ∧ 0 < a ∧ a ≤ 7/10 ∧ 0 ≤ z ∧ z < 1 ∧ 0 < den ∧
          2*out*(b1*rho + w) < room * (d*rho)^2)

/-- The optional improvement in odd dimensions affects only w, never U. -/
def firstDisk (dim : Nat) (b0 b1 q m alpha room : Rat) (h : Nat) : Bool :=
  let d : Rat := dim
  let K := 2*d*q - q*q
  let D := m*m - alpha
  let w := if dim % 2 = 1 then
    min (b1*K) ((m*hi ((1-b0)*D) + hi (D*((2*d-1)*b1 + (1-b0)*D)))^2)
    else b1*K
  let a := (h : Rat)/100
  let L := 1-a*a
  decide (q < L) && disk d q b1 room a ((L-q)/(2*d)) (hi K/(2*d)) (w/(4*d*d)) (some L)

/-- The second disk choice is used only in dimension six, with v=0. -/
def secondDisk (d b0 b1 q e y room : Rat) (h i : Nat) : Bool :=
  let K := 2*d*q - q*q
  let T := if b0 = 0 then d else min d (hi ((1-b0)*e/b0))
  let a := (h : Rat)/100
  let k := (i : Rat)/10
  let H := 2-q-(2+1/k)*a*a-(1+k)*y*y
  let Q := max 32 (2*(d-1) + (1+k)*T*T)
  let off := (hi K + (1+k)*y*T)/Q
  decide (0 < k ∧ 0 < H) && disk d q b1 room a (H/Q) off (b1*off*off) none

/-- Determinant estimate for the mixed block. -/
def determinant (dim : Nat) (q b1 m e t M room : Rat) : Bool :=
  let d : Rat := dim
  let r := min (hi e / d) (hi (q/(2*d)))
  let J := hi (M*(1+11*r*r)) +
    (1+14/5*r)*(11/10*q*hi M + 2*m/d/lo t)^2/(d-2)
  decide (0 < lo t ∧ 2*b1*((d/(d-2))^(dim-2)*J-((d-2)/d)^2) < room)

/-- Bound on the weighted contribution left over after treating the head
    and the tail.  A positive value must be beaten by a mixed-block test. -/
def budget (dim imbalance : Nat) (b0 b1 q t alpha M : Rat) : Rat :=
  let d : Rat := dim
  let v : Rat := imbalance
  let p : Rat := ((dim+imbalance)/2 : Nat)
  let j := d*d + v*v
  let u := 1-b1/2
  let lhs := (4*u*u*j*j/(j+2*d)-2*j)/d^2
  let g := (2*b0-b0*b0)*(1-(1-t)/(1+t)/d)^2
  let l := 1 - min q (2/3) / 2
  let z0 := 2*p*q/(d*d*l*lo l)
  let z0 := if 2/3 < q then
    let V := max (q*q*M) (2*q/((1-q/2)*lo (1-q/2)))
    max z0 ((hi V + hi (368/100*(p-1)*(q-2/3)))^2/d^2)
    else z0
  let t1 := lo ((1+alpha)/2)
  let z := max (((1-t)/(1+t))^2) ((1-t1)/(1+t1))
  let A := min 4 (8*u*u*d/(d+2)-2)
  let Z := z0*(1-A/4*(1-z)^2/(1+z))
  lhs + g - Z - 739/100*b1*b1*M

inductive Rule where
  | impossible
  | det
  | first (h : Nat)
  | second (h i : Nat)
  deriving Repr

/-- The rational leaf test. The cutoffs h and i are integer percentages
    and tenths respectively. Only the two stated disk formulas are allowed. -/
def accepts (dim imbalance : Nat) (box : Box) (rule : Rule) : Bool :=
  let d : Rat := dim
  let v : Rat := imbalance
  let ⟨b0,b1,d0,q,x0,x1⟩ := box
  let c := (d-1)/(d+1)
  let f := 1-2*b0+2*b0*b0-(1-4*b0+3*b0*b0)*(2*d0/d-(d0/d)^2)-c
  if f < 0 then true else
  let m := hi (f*d*d/(2*c*(1-b1)))
  let alpha := 1-q
  let t := lo alpha
  let x := max x0 (v-1+t)
  let y := min (min x1 m) (v+1-t)
  if x > y ∨ (dim%2 = 1 ∧ m*m < alpha) then true else
  let M := (1+alpha)/(2*alpha*t)
  let room := budget dim imbalance b0 b1 q t alpha M
  let e := m*m-x*x
  decide (0 < t ∧ 0 ≤ e ∧ 0 < room) &&
    match rule with
    | .impossible => false
    | .det => determinant dim q b1 m e t M room
    | .first h => firstDisk dim b0 b1 q m alpha room h
    | .second h i => dim == 6 && imbalance == 0 && secondDisk d b0 b1 q e y room h i

end PPT.Finite

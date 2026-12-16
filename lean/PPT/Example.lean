import Std

/-!
# Integer certificates for the rank-seven example

We clear the denominators at the outset: `row` applies a row of 1000 V,
`state` is 10^6 R and `form` is 2500 times the witness matrix. These
calculations certify the finite identities and inequalities, not the
argument about arbitrary complex vectors of small Schmidt rank.
-/

namespace PPT.Example

abbrev Mat := Nat → Nat → Int

/-- Weight matrix on the seven Hankel coefficients. -/
def weight : Mat
  | 0, 0 => 78
  | 1, 1 => 75
  | 2, 2 => 78
  | 3, 3 => 100
  | 4, 4 => 225
  | 5, 5 => 10000
  | 6, 6 => 3000000
  | 0, 4 | 4, 0 => 6
  | 1, 5 | 5, 1 => 49
  | 2, 6 | 6, 2 => 185
  | _, _ => 0

def skew : Mat
  | 2, 3 => 1
  | 3, 2 => -1
  | _, _ => 0

def row (i j : Nat) (h : Nat → Int) : Int :=
  1000 * h (i+j) + skew i j * h 1

/-- Apply the scaled map in each index of the weight matrix. -/
def state (i j k l : Nat) : Int :=
  row i j (fun s => row k l (weight s))

def pt (i j k l : Nat) : Int := state i l k j

/-- In a residue block b, order the basis by the second index j. -/
def block (b : Nat) : Mat :=
  fun j l => pt ((j+b)%4) j ((l+b)%4) l

def sum4 (f : Nat → Int) : Int := f 0 + f 1 + f 2 + f 3

def sum7 (f : Nat → Int) : Int :=
  sum4 f + f 4 + f 5 + f 6

def form : Mat
  | 0, 0 | 2, 2 => 2500
  | 4, 4 => 100
  | 0, 4 | 4, 0 => 500
  | 1, 1 => -4999
  | 1, 5 | 5, 1 => -500
  | _, _ => 0

def det2 (a : Mat) (i j k l : Nat) : Int :=
  a i k * a j l - a i l * a j k

def det3 (a : Mat) (i j k l m n : Nat) : Int :=
  a i l * det2 a j k m n - a i m * det2 a j k l n + a i n * det2 a j k l m

def det4 (a : Mat) : Int :=
  a 0 0 * det3 a 1 2 3 1 2 3 - a 0 1 * det3 a 1 2 3 0 2 3 +
  a 0 2 * det3 a 1 2 3 0 1 3 - a 0 3 * det3 a 1 2 3 0 1 2

/-- Bounds for the unscaled leading principal minors, in row order. -/
def lower : Mat
  | 0, 0 => 78
  | 0, 1 => 459
  | 0, 2 => 18723
  | 0, 3 => 15000000000
  | 1, 0 => 75
  | 1, 1 => 1416
  | 1, 2 => 12000000
  | 1, 3 => 16000000
  | 2, 0 => 78
  | 2, 1 => 7550
  | 2, 2 => 450000
  | 2, 3 => 3400000
  | 3, 0 => 100
  | 3, 1 => 7464
  | 3, 2 => 4200
  | 3, 3 => 25000000
  | _, _ => 0

/-- Recover the seven coefficients by reading rows and symmetrizing the
two entries affected by the perturbation. -/
def readout (x : Mat) : Nat → Int
  | 0 => 2 * x 0 0
  | 1 => 2 * x 0 1
  | 2 => 2 * x 0 2
  | 3 => 2 * x 0 3
  | 4 => 2 * x 1 3
  | 5 => x 2 3 + x 3 2
  | 6 => 2 * x 3 3
  | _ => 0

/-- On the seven columns of the scaled V, the readout gives 2000 I. -/
theorem readout_columns :
    ∀ i j : Fin 7,
      readout (fun a b => row a b (fun t => if t = j.val then 1 else 0)) i.val =
      if i = j then 2000 else 0 := by
  decide +kernel

/-- The nonzero entries of T consist of three pairs and one singleton.
The two leading minors of each paired block, and T₃₃, are positive. -/
theorem weight_minors :
    (∀ i : Fin 7, 0 < weight i.val i.val) ∧
    (∀ i : Fin 3, 0 < det2 weight i.val (i.val+4) i.val (i.val+4)) ∧
    (∀ i j : Fin 7, weight i.val j.val = weight j.val i.val ∧
      (i.val % 4 ≠ j.val % 4 → weight i.val j.val = 0)) := by
  decide +kernel

/-- The trace before scaling is 60430740003 / 20000. -/
theorem normalization :
    20000 * sum4 (fun i => sum4 (fun j => state i j i j)) =
      1000000 * 60430740003 := by
  decide +kernel

/-- Symmetry and vanishing between distinct residue classes. -/
theorem pt_structure :
    ∀ i j k l : Fin 4,
      pt i.val j.val k.val l.val = pt k.val l.val i.val j.val ∧
      pt i.val j.val k.val l.val =
        (if (i.val+4-j.val)%4 = (k.val+4-l.val)%4
         then block ((i.val+4-j.val)%4) j.val l.val else 0) := by
  decide +kernel

/-- One, two, three or four factors of 10^6 account for the scaling. -/
theorem pt_minors :
    ∀ b : Fin 4,
      (∀ j : Fin 4, 0 < lower b.val j.val) ∧
      1000000 * lower b.val 0 ≤ block b.val 0 0 ∧
      1000000^2 * lower b.val 1 ≤ det2 (block b.val) 0 1 0 1 ∧
      1000000^3 * lower b.val 2 ≤ det3 (block b.val) 0 1 2 0 1 2 ∧
      1000000^4 * lower b.val 3 ≤ det4 (block b.val) := by
  decide +kernel

/-- The unscaled trace pairing of the witness with T is -217/100. -/
theorem witness_pairing :
    100 * sum7 (fun i => sum7 (fun j => form i j * weight j i)) =
      2500 * (-217) := by
  decide +kernel

end PPT.Example

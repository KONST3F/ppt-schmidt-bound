import PPT.Finite.Tests

/-!
A cover is a tree of closed bisections. Internal nodes specify the axis;
a leaf chooses a test, but carries neither a numerical result nor an
assumption about that test. The cut formulation below applies to arbitrary
real points without needing a construction of the real numbers in Lean.
-/

namespace PPT.Finite

inductive Axis where
  | beta
  | delta
  | x
  deriving Repr

def splitBox (b : Box) : Axis → Box × Box
  | .beta =>
    let m := (b.b0+b.b1)/2
    ({ b with b1 := m }, { b with b0 := m })
  | .delta =>
    let m := (b.d0+b.q)/2
    ({ b with q := m }, { b with d0 := m })
  | .x =>
    let m := (b.x0+b.x1)/2
    ({ b with x1 := m }, { b with x0 := m })

inductive Plan where
  | leaf (rule : Rule)
  | split (axis : Axis) (low high : Plan)
  deriving Repr

def check (d v : Nat) (b : Box) : Plan → Bool
  | .leaf rule => accepts d v b rule
  | .split axis low high =>
    let children := splitBox b axis
    check d v children.1 low && check d v children.2 high

def leaves : Plan → Nat
  | .leaf _ => 1
  | .split _ low high => leaves low + leaves high

def depth : Plan → Nat
  | .leaf _ => 0
  | .split _ low high => 1 + max (depth low) (depth high)

/-- For a real point x, take `above q` to mean q ≤ x and `below q` to
    mean x ≤ q. No decision procedure on the point is required. -/
structure Cut where
  above : Rat → Prop
  below : Rat → Prop
  total : ∀ q, below q ∨ above q

structure Point where
  beta : Cut
  delta : Cut
  x : Cut

def Inside (pt : Point) (b : Box) : Prop :=
  pt.beta.above b.b0 ∧ pt.beta.below b.b1 ∧
  pt.delta.above b.d0 ∧ pt.delta.below b.q ∧
  pt.x.above b.x0 ∧ pt.x.below b.x1

theorem closed_bisection (pt : Point) (b : Box) (a : Axis) (h : Inside pt b) :
    Inside pt (splitBox b a).1 ∨ Inside pt (splitBox b a).2 := by
  obtain ⟨hb0,hb1,hd0,hq,hx0,hx1⟩ := h
  cases a with
  | beta =>
    cases pt.beta.total ((b.b0+b.b1)/2) with
    | inl hl => exact .inl ⟨hb0,hl,hd0,hq,hx0,hx1⟩
    | inr hr => exact .inr ⟨hr,hb1,hd0,hq,hx0,hx1⟩
  | delta =>
    cases pt.delta.total ((b.d0+b.q)/2) with
    | inl hl => exact .inl ⟨hb0,hb1,hd0,hl,hx0,hx1⟩
    | inr hr => exact .inr ⟨hb0,hb1,hr,hq,hx0,hx1⟩
  | x =>
    cases pt.x.total ((b.x0+b.x1)/2) with
    | inl hl => exact .inl ⟨hb0,hb1,hd0,hq,hx0,hl⟩
    | inr hr => exact .inr ⟨hb0,hb1,hd0,hq,hr,hx1⟩

/-- A witness records that the successful leaf is descended from the
    specified initial box, not merely some box with the same dimensions. -/
inductive Descends (root : Box) : Box → Prop where
  | refl : Descends root root
  | low {b : Box} (a : Axis) : Descends root b → Descends root (splitBox b a).1
  | high {b : Box} (a : Axis) : Descends root b → Descends root (splitBox b a).2

def Covered (d v : Nat) (pt : Point) : Prop :=
  ∃ (b : Box) (r : Rule), Descends (initial d v) b ∧ Inside pt b ∧ accepts d v b r = true

/-- The arithmetic verifier never discards an uncovered branch. -/
theorem check_sound {d v : Nat} {pt : Point} {b : Box} (p : Plan)
    (hd : Descends (initial d v) b) (hi : Inside pt b) (hc : check d v b p = true) :
    Covered d v pt := by
  induction p generalizing b with
  | leaf r => exact ⟨b, r, hd, hi, hc⟩
  | split a l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at hc
    cases closed_bisection pt b a hi with
    | inl hl => exact ihl (.low a hd) hl hc.1
    | inr hr => exact ihr (.high a hd) hr hc.2

/-- A plan packaged together with its arithmetic check. -/
structure Checked (d v : Nat) (b : Box) where
  plan : Plan
  pass : check d v b plan = true

/-- Composition allows the kernel to check large subtrees separately. -/
def join {d v : Nat} {b : Box} (a : Axis)
    (l : Checked d v (splitBox b a).1) (r : Checked d v (splitBox b a).2) :
    Checked d v b :=
  ⟨.split a l.plan r.plan, by simp only [check, l.pass, r.pass, Bool.and_self]⟩

structure Row where
  d : Nat
  v : Nat
  tree : Checked d v (initial d v)

/-- Every admissible dimension/sign case occurs in the portfolio. -/
def census (rs : List Row) : Bool :=
  (List.range 26).all fun k =>
    let d := k + 6
    (List.range (d+1)).all fun v =>
      if v % 2 = d % 2 then rs.any (fun r => r.d == d && r.v == v)
      else true

theorem census_sound (rs : List Row) (hc : census rs = true)
    (d v : Nat) (hd : 6 ≤ d) (hd' : d ≤ 31)
    (hv : v ≤ d) (hp : v % 2 = d % 2) :
    ∃ p : Plan, check d v (initial d v) p = true := by
  unfold census at hc
  have hd0 : d-6 ∈ List.range 26 := List.mem_range.mpr (by omega)
  have hlo := List.all_eq_true.mp hc (d-6) hd0
  rw [Nat.sub_add_cancel hd] at hlo
  have hhi := List.all_eq_true.mp hlo v (List.mem_range.mpr (by omega))
  simp only [hp, ite_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhi
  obtain ⟨⟨a,b,c⟩, _, ha, hb⟩ := hhi
  change a = d at ha
  change b = v at hb
  subst a b
  exact ⟨c.plan, c.pass⟩

end PPT.Finite

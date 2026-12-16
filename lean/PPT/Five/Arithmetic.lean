import PPT.Finite.Cover

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox closed_bisection)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def scale : Nat := 1000000000

def tick (r : Rat) : Nat := Nat.sqrt (scale * scale * r.num.natAbs / r.den)

def lo (r : Rat) : Rat := mkRat (tick r) scale

def hi (r : Rat) : Rat := mkRat (tick r + 1 : Nat) scale

private theorem cmp (n d : Nat) (hd : 0 < d) (r : Rat) (hr : 0 ≤ r) :
    mkRat n d ≤ r ↔ n * r.den ≤ d * r.num.natAbs := by
  have hd' := Int.natCast_pos.mpr hd
  have hq := Int.natCast_pos.mpr r.den_pos
  rw [← Rat.divInt_ofNat, Rat.le_iff_sub_nonneg]
  conv => lhs; rhs; lhs; rw [← Rat.num_divInt_den r]
  rw [Rat.divInt_sub_divInt _ _ (Int.ne_of_gt hq) (Int.ne_of_gt hd'),
    Rat.divInt_nonneg_iff_of_pos_right (Int.mul_pos hq hd'), Int.sub_nonneg,
    ← Int.ofNat_le, Int.natCast_mul, Int.natCast_mul,
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr), Int.mul_comm r.num]

theorem root_enclosure (r : Rat) (hr : 0 ≤ r) :
    0 ≤ lo r ∧ lo r * lo r ≤ r ∧ r < hi r * hi r := by
  have hscale : 0 < scale := by decide
  have h2 := Nat.mul_pos hscale hscale
  refine ⟨?_, ?_, ?_⟩
  · rw [lo, ← Rat.divInt_ofNat,
        Rat.divInt_nonneg_iff_of_pos_right (Int.natCast_pos.mpr hscale)]
    exact Int.natCast_nonneg _
  · rw [lo, Rat.mkRat_mul_mkRat, ← Int.natCast_mul, cmp _ _ h2 r hr]
    exact (Nat.le_div_iff_mul_le r.den_pos).mp (Nat.sqrt_le _)
  · rw [← Rat.not_le, hi, Rat.mkRat_mul_mkRat, ← Int.natCast_mul, cmp _ _ h2 r hr,
        Nat.not_le]
    exact (Nat.div_lt_iff_lt_mul r.den_pos).mp (Nat.lt_succ_sqrt _)

def frac (h : Nat) : Rat := (h : Rat)/100

def primitiveQ (a : Rat) : Rat :=
  let L := 1-a*a
  let s := lo (1-L/2)
  let sh := hi (1-L/2)
  let bulk := max (7/16) (hi (4*L+15/2)/(2*(1+s)^2))
  let N := fun x => L-2*x+2*x*x
  let D := fun x => L+2*x+2*x*x
  let V := fun x => 4*L/x-1/2+8*x
  (List.range 128).foldl (fun u (i : Nat) =>
    let x := a+(sh-a)*(i : Rat)/128
    let y := a+(sh-a)*((i+1 : Nat) : Rat)/128
    max u (max (N x) (N y)/(3*L)*(1/(1+x)+1/(D x))*hi (max (V x) (V y)))) bulk

-- Outward values computed by the rational primitive checker above.
def primitiveTable : Nat → Option Rat
  | 25 => some (1170/1000)
  | 27 => some (1059/1000)
  | 28 => some (1008/1000)
  | 29 => some (960/1000)
  | 30 => some (916/1000)
  | 31 => some (873/1000)
  | 32 => some (834/1000)
  | 33 => some (796/1000)
  | 34 => some (761/1000)
  | 35 => some (727/1000)
  | 36 => some (695/1000)
  | 37 => some (665/1000)
  | 38 => some (636/1000)
  | 39 => some (609/1000)
  | 40 => some (583/1000)
  | 41 => some (559/1000)
  | 42 => some (535/1000)
  | 43 => some (524/1000)
  | 44 => some (522/1000)
  | 45 => some (519/1000)
  | 50 => some (506/1000)
  | 55 => some (492/1000)
  | 60 => some (477/1000)
  | 65 => some (461/1000)
  | 70 => some (445/1000)
  | _ => none


theorem primitiveTable_sound (h : Nat) (B : Rat) (hb : primitiveTable h = some B) :
    primitiveQ (frac h) ≤ B := by
  unfold primitiveTable at hb
  split at hb
  all_goals first
    | simp only [Option.some.injEq] at hb
      subst B
      decide +kernel
    | cases hb

def f (beta delta : Rat) : Rat :=
  let h := delta/5
  1-2*beta+2*beta*beta-(1-2*beta)^2*(2*h-h*h)-2/3

def headCost (A l : Rat) : Rat :=
  if l=0 then 0 else
  let V := max ((2-l)/(2*lo (1-l))) (1/(lo (1-l/2)))
  (V-1)*(4*V*(V+1)-2*A)

def headBound (v : Nat) (u q : Rat) : Rat :=
  let J := 25+(v : Rat)^2
  let p : Rat := (((5+v)/2 : Nat) : Rat)
  let A := min 4 (8*u*u*J/(J+10)-2)
  let cut := min q (2/3)
  let base := if cut=0 then 0 else p*q*headCost A cut/(25*cut)
  if q ≤ cut then base else
  (List.range 16).foldl (fun acc (i : Nat) =>
      let ell := cut+(q-cut)*((i+1 : Nat) : Rat)/16
      let r := (q-cut)*((16-i : Nat) : Rat)/16
      max acc ((hi (headCost A ell)+hi ((p-1)*headCost A r))^2/25)) base

inductive Rule where
  | empty
  | det
  | first (h : Nat)
  deriving Repr, DecidableEq

def rootBox : Box := ⟨0,1/4,0,14/15,0,5⟩

def accepts (v : Nat) (box : Box) (rule : Rule) : Bool :=
  let ⟨b0,b1,d0,q,x0,x1⟩ := box
  let fp := f b0 d0
  if fp < 0 then rule == .empty else
  let m2 := 25*fp/((1-b1)*(2/3+lo ((2/3)^2+25*fp/15)))
  let a := 1-q
  let t := lo a
  let xlo := max x0 ((v : Rat)-1+t)
  let xhi := min (min x1 ((v : Rat)+1-t)) (hi m2)
  if xhi < xlo ∨ m2 < a then rule == .empty else
  let u := 1-b1/2
  let g := (2*b0-b0*b0)*(1-(1-t)/(5*(1+t)))^2
  let M := (1+a)/(2*a*t)
  let J := 25+(v : Rat)^2
  let lhs := (4*u*u*J*J/(J+10)-2*J)/25
  let room := lhs+g-headBound v u q-739/100*b1*b1*M
  let e := max 0 (m2-xlo*xlo)
  let x2 := max 0 (xhi*xhi-a)
  match rule with
  | .empty => false
  | .det =>
    let r := min (hi e / 5) (hi (q/10))
    let r := if v=1 then min r (hi (x2/5)) else r
    let Jd := hi (M*(1+11*r*r)) +
      (1+14/5*r)*(11/10*q*hi M+2*hi m2/(5*lo t))^2/3
    decide (0 < lo t ∧ 2*b1*((5/3)^3*Jd-(3/5)^2) < room)
  | .first h =>
    match primitiveTable h with
    | none => false
    | some B =>
      let K := 10*q-q*q
      let w := min (b1*K)
        ((xhi*hi ((1-b0)*e)+hi (x2*(9*b1+(1-b0)*e)))^2)
      let T := if b0=0 then 5 else min 5 (hi ((1-b0)*e/b0))
      let C := min (hi K) (xhi*T+hi (x2*(9+T*T)))
      let a0 := frac h
      let L := 1-a0*a0
      let rho := (L-q)/10
      let o := C/10
      let U := (hi (rho+o*o)+o)^2
      decide (q < L ∧ U ≤ 1/2 ∧
        2*(B*(q+5*rho)+5*U*rho/4)^2*(b1*rho+w/100) < room*(5*rho)^2)

inductive Plan where
  | leaf (r : Rule)
  | split (a : Axis) (l r : Plan)
  deriving Repr

def check (v : Nat) (b : Box) : Plan → Bool
  | .leaf rule => accepts v b rule
  | .split a l r => check v (splitBox b a).1 l && check v (splitBox b a).2 r

structure Checked (v : Nat) (b : Box) where
  plan : Plan
  pass : check v b plan = true

def join {v : Nat} {b : Box} (a : Axis)
    (l : Checked v (splitBox b a).1) (r : Checked v (splitBox b a).2) : Checked v b :=
  ⟨.split a l.plan r.plan, by simp only [check, l.pass, r.pass, Bool.and_self]⟩

deriving instance DecidableEq for Box

def joinLiterals {v : Nat} {b bl br : Box} (a : Axis)
    (l : Checked v bl) (r : Checked v br)
    (hl : bl = (splitBox b a).1) (hr : br = (splitBox b a).2) : Checked v b :=
  join a (cast (congrArg (Checked v) hl) l) (cast (congrArg (Checked v) hr) r)

theorem sound {v : Nat} {b : Box} {pt : Point}
    (p : Plan) (hb : Descends rootBox b) (hi : Inside pt b)
    (hc : check v b p = true) :
    ∃ b' r, Descends rootBox b' ∧ Inside pt b' ∧ accepts v b' r = true := by
  induction p generalizing b with
  | leaf r => exact ⟨b,r,hb,hi,hc⟩
  | split a l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at hc
    cases closed_bisection pt b a hi with
    | inl hl => exact ihl (.low a hb) hl hc.1
    | inr hr => exact ihr (.high a hb) hr hc.2

/-- Cover interface: every closed cut through b reaches a passing descendant. -/
def LocalCover (v : Nat) (b : Box) : Prop :=
  Descends rootBox b → ∀ pt, Inside pt b →
    ∃ b' r, Descends rootBox b' ∧ Inside pt b' ∧ accepts v b' r = true

theorem coverOfChecked {v : Nat} {b : Box} (c : Checked v b) : LocalCover v b :=
  fun hb _ hi => sound c.plan hb hi c.pass

theorem joinCovers {v : Nat} {b bl br : Box} (a : Axis)
    (l : LocalCover v bl) (r : LocalCover v br)
    (hl : bl = (splitBox b a).1) (hr : br = (splitBox b a).2) : LocalCover v b := by
  subst bl
  subst br
  intro hb pt hpt
  rcases closed_bisection pt b a hpt with hpt|hpt
  · exact l (.low a hb) pt hpt
  · exact r (.high a hb) pt hpt

def codeChoices : Array Nat := #[25,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,50,55,60,65,70]

def decoded (s : String) : Option Plan :=
  let step : Option (List Plan) → Char → Option (List Plan) := fun st? k => do
    let st ← st?
    match k with
    | 'E' => pure (Plan.leaf .empty :: st)
    | 'T' => pure (Plan.leaf .det :: st)
    | 'B' | 'D' | 'X' =>
      let a := if k = 'B' then Axis.beta else if k = 'D' then Axis.delta else Axis.x
      match st with
      | l :: r :: rest => pure (Plan.split a l r :: rest)
      | _ => none
    | _ =>
      if k.toNat < 'a'.toNat then none else
        pure (Plan.leaf (.first (← codeChoices[k.toNat-'a'.toNat]?)) :: st)
  match s.toList.reverse.foldl step (some []) with
  | some [p] => some p
  | _ => none

def decode (s : String) : Plan := (decoded s).getD (.leaf .empty)

def leaves : Plan → Nat
  | .leaf _ => 1
  | .split _ l r => leaves l + leaves r

def depth : Plan → Nat
  | .leaf _ => 0
  | .split _ l r => 1 + max (depth l) (depth r)

end PPT.Five

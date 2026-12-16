import PPT.BalancedInput

/-!
# Unitary rotation of a pair of angular coordinates

At a fixed angle write A=R, B=DR, c=cos θ and q=i sin θ. The two
identities c A + q B = I and q A + c B = Z determine the rotated
coordinates. No normality or self-adjointness is assumed.
-/

namespace PPT.Inertia
open Lean.Grind PPT.Trace PPT.Singular Std
open PPT.Bridge.ResolventCount PPT.Bridge.Exchange
open Lean.Grind.OrderedRing
open PPT.Bridge.Harmonics
attribute [local instance] Semiring.natCast
attribute [local instance] Ring.intCast
noncomputable section
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Hermitian K]
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {I Θ : Type} {n m v : Nat}

def traceMass (A : Matrix n K) := sq (tr (Frame.fin n) A)
def coupling (A B : Matrix n K) := traceMass (mul (Frame.fin n) A B)

theorem coupling_comm (A B : Matrix n K) : coupling A B = coupling B A := by
  unfold coupling traceMass
  rw [tr_cycle]

theorem coupled_scale (A B : Matrix n K) (u v : K) :
    coupling (smul u A) (smul v B) = sq u * sq v * coupling A B := by
  unfold coupling traceMass
  rw [smul_mul,mul_smul,tr_smul,tr_smul,sq_mul,sq_mul]
  grind

theorem coupled_left (A B : Matrix n K) (u : K) :
    coupling (smul u A) B = sq u * coupling A B := by
  unfold coupling traceMass
  rw [smul_mul,tr_smul,sq_mul]

def Rotated (A B Z : Matrix n K) : Prop :=
  ∃ c q : K, bar c = c ∧ bar q = -q ∧ c*c-q*q = 1 ∧
    add (smul c A) (smul q B) = eye n K ∧
    add (smul q A) (smul c B) = Z

theorem rotate_pair {c q : K} (hc : bar c = c) (hq : bar q = -q) (ht : c*c-q*q = 1)
    (x y : K) : sq x + sq y = sq (c*x+q*y) + sq (q*x+c*y) := by
  simp only [sq,Hermitian.bar_add,Hermitian.bar_mul,hc,hq]
  have := congrArg (fun z => z*(x*bar x+y*bar y)) ht
  grind

theorem Rotated.trace {A B Z : Matrix n K} (h : Rotated A B Z) :
    traceMass A + traceMass B = (n:K)*(n:K) + traceMass Z := by
  obtain ⟨c,q,hc,hq,ht,hi,hz⟩ := h
  have he := rotate_pair hc hq ht (tr (Frame.fin n) A) (tr (Frame.fin n) B)
  have hu := congrArg (tr (Frame.fin n)) hi
  have hv := congrArg (tr (Frame.fin n)) hz
  simp only [tr_add,tr_smul,tr_eye] at hu hv
  rw [hu,hv,show sq (n:K) = (n:K)*(n:K) by rw [sq,(Squares.natural n).real]] at he
  exact he

theorem Rotated.row {A B Z : Matrix n K} (h : Rotated A B Z) (X : Matrix n K) :
    coupling A X + coupling B X = traceMass X + coupling Z X := by
  obtain ⟨c,q,hc,hq,ht,hi,hz⟩ := h
  let F := Frame.fin n
  have he := rotate_pair hc hq ht (tr F (mul F A X)) (tr F (mul F B X))
  have hu := congrArg (fun M => tr F (mul F M X)) hi
  have hv := congrArg (fun M => tr F (mul F M X)) hz
  simp only [F,add_mul,smul_mul,tr_add,tr_smul,eye_left] at hu hv he
  rw [hu,hv] at he
  exact he

theorem Rotated.square {A B Z : Matrix n K} (h : Rotated A B Z) :
    coupling A A + 2*coupling A B + coupling B B =
      (n:K)*(n:K) + 2*traceMass Z + coupling Z Z := by
  have ha := h.row A
  have hb := h.row B
  have hz := h.row Z
  rw [coupling_comm B A,coupling_comm Z A] at ha
  rw [coupling_comm Z B] at hb
  have := h.trace
  grind

/-- Coupling of one matrix against a list of tail matrices. -/
def mixedRow (s : List I) (X : I → Matrix n K) (A : Matrix n K) :=
  total s (fun i => coupling A (X i))

def block (s : List I) (X : I → Matrix n K) :=
  total s (fun i => mixedRow s X (X i))

theorem mixed_scale (s : List I) (X : I → Matrix n K) (A : Matrix n K) (u : K) :
    mixedRow s X (smul u A) = sq u * mixedRow s X A := by
  simp only [mixedRow,coupled_left,total_left]

theorem block_cons (i : I) (s : List I) (X : I → Matrix n K) :
    block (i::s) X = coupling (X i) (X i) + 2*mixedRow s X (X i) + block s X := by
  change (coupling (X i) (X i) + mixedRow s X (X i)) + total s
    (fun j => coupling (X j) (X i) + mixedRow s X (X j)) = _
  rw [total_add]
  have h : (fun j => coupling (X j) (X i)) = fun j => coupling (X i) (X j) := by
    funext j
    rw [coupling_comm]
  rw [h]
  unfold block mixedRow
  grind

theorem block_map {J : Type} (s : List I) (f : I → J) (X : J → Matrix n K) :
    block (s.map f) X = block s (fun i => X (f i)) := by
  simp only [block,mixedRow,total_map]

theorem mixed_map {J : Type} (s : List I) (f : I → J) (X : J → Matrix n K) (A : Matrix n K) :
    mixedRow (s.map f) X A = mixedRow s (fun i => X (f i)) A := by
  simp only [mixedRow,total_map]

theorem Rotated.mixed {A B Z : Matrix n K} (h : Rotated A B Z)
    (s : List I) (X : I → Matrix n K) :
    mixedRow s X A + mixedRow s X B =
      total s (fun i => traceMass (X i)) + mixedRow s X Z := by
  unfold mixedRow
  rw [← total_add,← total_add]
  apply congrArg (total s)
  funext i
  exact h.row (X i)

theorem block_pair (i j : I) (s : List I) (X : I → Matrix n K) :
    block (i::j::s) X =
      coupling (X i) (X i) + 2*coupling (X i) (X j) + coupling (X j) (X j) +
      2*(mixedRow s X (X i)+mixedRow s X (X j)) + block s X := by
  rw [block_cons,block_cons]
  change coupling (X i) (X i) + 2*(coupling (X i) (X j) + mixedRow s X (X i)) + _ = _
  grind

def tailProducts (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) (A : Matrix n K)
    (i : Fin (m+1)) := mul (Frame.fin n) (weightedTail a Y i) A

/-- Exact expansion, before rotating either of the two leading
coordinates. The full tail retains its original weights. -/
theorem weighted_blocks (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) (A : Matrix n K) :
    let B := mul (Frame.fin n) (Y 0) A
    let w := sq (a 0)
    let X := tailProducts a Y A
    let s := tailPencil m
    energyScore (Frame.fin (m+1)).opt.items (wholePencil a Y) A =
      coupling A A + 2*w*coupling A B + w*w*coupling B B +
      2*(mixedRow s X A + w*mixedRow s X B) + block s X := by
  let M := fun i => mul (Frame.fin n) (wholePencil a Y i) A
  change block (none :: (List.finRange (m+1)).map some) M = _
  rw [List.finRange_succ,List.map_cons,block_pair,
    mixed_map _ some M (M none),mixed_map _ some M (M (some 0)),block_map]
  have he : M none = A := eye_left _
  have ho : M (some 0) = smul (a 0) (mul (Frame.fin n) (Y 0) A) :=
    smul_mul _ _ _ _
  have hX : (fun i => M (some i)) = tailProducts a Y A := rfl
  rw [he,ho,hX,coupling_comm A (smul _ _),coupled_left,coupling_comm (mul _ _ _) A,coupled_scale,mixed_scale]
  unfold tailPencil
  grind

/-- The angular energy identity with all three cost terms retained.
The last two terms on the left are discarded only *after* taking
a positive mean. -/
theorem rotated_energy (a : Fin (m+1) → K) (Y : Fin (m+1) → Matrix n K) (A Z : Matrix n K)
    (h : Rotated A (mul (Frame.fin n) (Y 0) A) Z) :
    let B := mul (Frame.fin n) (Y 0) A
    let w := sq (a 0)
    let X := tailProducts a Y A
    let s := tailPencil m
    energyScore (Frame.fin (m+1)).opt.items (wholePencil a Y) A +
      (1-w*w)*(traceMass B+coupling Z B) +
      (1-w)*(1-w)*coupling A B + 2*(1-w)*mixedRow s X B =
      2*(traceMass A + traceMass B) + (coupling Z Z - (n:K)*(n:K)) +
      2*(traceScore s (weightedTail a Y) A + mixedRow s X Z) +
      energyScore s (weightedTail a Y) A := by
  let B := mul (Frame.fin n) (Y 0) A
  let X := tailProducts a Y A
  let s := tailPencil m
  have he : traceScore s (weightedTail a Y) A = total s (fun i => traceMass (X i)) := rfl
  have ht : energyScore s (weightedTail a Y) A = block s X := rfl
  change energyScore _ _ A + _ + _ + _ = 2*(traceMass A+traceMass B) +
    (coupling Z Z - (n:K)*(n:K)) + 2*(traceScore s (weightedTail a Y) A + mixedRow s X Z) +
    energyScore s (weightedTail a Y) A
  rw [weighted_blocks,he,ht,← h.mixed s X,h.trace]
  have hs := h.square
  have hr := h.row B
  unfold B X s at *
  rw [← hr]
  grind

end
end PPT.Inertia


import PPT.LDL
import PPT.Ensemble
import PPT.Example

/-!
The explicit rank-seven example. All tabulated data are generated from
the same Hankel matrix and its weight. The kernel checks the rational
pivots, change of block coordinates and exact rank certificates.
-/

namespace PPT.Example
open Lean.Grind
open Lean.Grind.Field.NormNum
open PPT.Trace PPT.Singular PPT.Rational
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K]

abbrev Quad := Fin 4 × Fin 4
abbrev Hept := Fin 7
def F4 : Frame (Fin 4) := Frame.fin 4
def F7 : Frame Hept := Frame.fin 7
def F44 : Frame Quad := F4.prod F4

def ε : Rat := 1/1000
def densityTrace : Rat := 60430740003/20000
def scaledTrace : Rat := 3021537000150
def Rint (i j : Quad) : Int := state i.1.val i.2.val j.1.val j.2.val
def rhoR : Quad → Quad → Rat := fun i j => (Rint i j : Rat) / scaledTrace

def rho : State (Fin 4) (Fin 4) K := map rhoR
def T₀ (i j : Hept) : Int := weight i.val j.val
def V₀ (i : Quad) (j : Hept) : Int :=
  row i.1.val i.2.val (fun k => if k=j.val then 1 else 0)
def T : Hept → Hept → Rat := fun i j => T₀ i j
def V : Quad → Hept → Rat := fun i j => V₀ i j

private theorem densityTrace_pos : 0 < densityTrace := by decide +kernel
private theorem scaledTrace_pos : 0 < scaledTrace := by decide +kernel
private theorem rho_traceR : tr F44 rhoR = 1 := by decide +kernel

theorem normalized [IsCharP K 0] : tr F44 (rho (K:=K)) = 1 := by
  simp only [tr,rho,map,← total_cast]
  change Rational.cast (tr F44 rhoR) = 1
  rw [rho_traceR,cast_one]

private theorem T_sym : ∀ i j, T i j=T j i := by decide +kernel
private theorem T_pivots : pivots T := by decide +kernel

private theorem Rint_fact :
    ∀ i j k l : Fin 4, Rint (i,j) (k,l) =
       (mulInt F7 (mulInt F7 V₀ T₀) (fun a t => V₀ t a)) (i,j) (k,l) := by
  decide +kernel

private theorem map_T_pos [Hermitian K] [IsCharP K 0] :
    HasGram (map (fun i j => T i j / scaledTrace) : Hept → Hept → K) := by
  have h := gram_of_pivots (K:=K) T T_sym T_pivots
  have hw : 0 ≤ scaledTrace⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr scaledTrace_pos)
  have he := gram_scale scaledTrace⁻¹ hw h
  have E : (fun i j => (Rational.cast scaledTrace⁻¹ : K) * map T i j) =
      map (fun i j => T i j / scaledTrace) := by
    funext i j
    change (ofRat scaledTrace⁻¹ : K) * ofRat (T i j) = ofRat (T i j / scaledTrace)
    rw [ofRat_div,ofRat_inv,Field.div_eq_mul_inv]
    grind
  rwa [E] at he

private theorem rhoR_fact (i j : Quad) :
    rhoR i j = (mul F7 (mul F7 V (fun a b => T a b / scaledTrace)) (fun a t => V t a)) i j := by
  have h := congrArg (fun (t : Int) => (t : Rat)) (Rint_fact i.1 i.2 j.1 j.2)
  have H : (Rint i j : Rat) = (mul F7 (mul F7 V T) (fun a t => V t a)) i j := by
    have e₁ := congrFun (congrFun (mul_intCast (K:=Rat) F7 (mulInt F7 V₀ T₀) (fun a t => V₀ t a)) i) j
    have e₂ := mul_intCast (K:=Rat) F7 V₀ T₀
    rw [e₂] at e₁
    exact h.trans e₁
  rw [rhoR,H]
  simp only [mul, Field.div_eq_mul_inv]
  rw [← total_right]
  apply congrArg (total F7.items)
  funext a
  have E : total F7.items (fun k => V i k * (T k a * scaledTrace⁻¹)) =
      total F7.items (fun k => V i k * T k a) * scaledTrace⁻¹ := by
    rw [← total_right]
    simp only [Semiring.mul_assoc]
  rw [E]
  grind

theorem rho_positive [Hermitian K] [IsCharP K 0] : Positive (rho (K:=K)) := by
  have HG := gram_sandwich F7 (map V : Quad → Hept → K) (map_T_pos (K:=K))
  have E : (mul F7 (mul F7 (map V : Quad → Hept → K)
      (map (fun i j => T i j / scaledTrace))) (adj (map V))) = rho := by
    have hV : (adj (map V) : Hept → Quad → K) = map (fun a i => V i a) := by
      funext a i
      unfold adj map
      rw [bar_cast]
    rw [hV,← map_mul,← map_mul]
    funext a b
    exact congrArg (Rational.cast (K:=K)) (rhoR_fact a b).symm
  rwa [E] at HG

/-! Block coordinates are (first minus second mod 4, second). -/
def place (p : Quad) : Quad := (p.1+p.2,p.2)
def split (p : Quad) : Quad := (p.1 - p.2,p.2)

private theorem place_split : ∀ i j : Fin 4, place (split (i,j))=(i,j) := by decide +kernel
private theorem split_place : ∀ i j : Fin 4, split (place (i,j))=(i,j) := by decide +kernel

def gammaBlock (b : Fin 4) : Matrix 4 Rat :=
  fun i j => gamma rhoR (place (b,i)) (place (b,j))

private theorem gamma_block_entries : ∀ b c i j : Fin 4,
    gamma rhoR (place (b,i)) (place (c,j)) =
      if b=c then gammaBlock b i j else 0 := by
  decide +kernel

private theorem gammaBlock_sym : ∀ b i j : Fin 4, gammaBlock b i j=gammaBlock b j i := by decide +kernel
/-- Leading minors of the exact 10^6-scaled integer blocks. -/
def leadingInteger (b k : Fin 4) : Int :=
  let Z := block b.val
  match k.val with
  | 0 => Z 0 0
  | 1 => det2 Z 0 1 0 1
  | 2 => det3 Z 0 1 2 0 1 2
  | _ => det4 Z

/-- These products and the previously checked minors are the same
positive quantities, after dividing by the normalization factor. -/
theorem pivot_products_are_minors : ∀ b k : Fin 4,
    pivotProduct (gammaBlock b) (k.val+1) =
      (leadingInteger b k : Rat) / scaledTrace^(k.val+1) := by
  decide +kernel

private theorem leading_int_pos (b k : Fin 4) : 0 < leadingInteger b k := by
  obtain ⟨hp,h0,h1,h2,h3⟩ := pt_minors b
  have E : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases E with rfl|rfl|rfl|rfl
  · exact Int.lt_of_lt_of_le (Int.mul_pos (by decide : (0:Int)<1000000) (hp 0)) h0
  · exact Int.lt_of_lt_of_le (Int.mul_pos (by decide : (0:Int)<1000000^2) (hp 1)) h1
  · exact Int.lt_of_lt_of_le (Int.mul_pos (by decide : (0:Int)<1000000^3) (hp 2)) h2
  · exact Int.lt_of_lt_of_le (Int.mul_pos (by decide : (0:Int)<1000000^4) (hp 3)) h3

private theorem gammaBlock_pivots (b : Fin 4) : pivots (gammaBlock b) := by
  apply pivots_of_products
  intro k
  rw [pivot_products_are_minors,Rat.div_def]
  apply Rat.mul_pos _ (Rat.inv_pos.mpr (Rat.pow_pos scaledTrace_pos))
  exact Rat.intCast_lt_intCast.mpr (leading_int_pos b k)

theorem gamma_positive [Hermitian K] [IsCharP K 0] : Positive (gamma (rho (K:=K))) := by
  have g : ∀ b, HasGram (map (gammaBlock b) : Matrix 4 K) := fun b =>
    gram_of_pivots (gammaBlock b) (gammaBlock_sym b) (gammaBlock_pivots b)
  have G := gram_reindex split (gram_block_diagonal (fun b => map (gammaBlock b)) g)
  suffices E : (fun i j => if (split i).1=(split j).1 then
      (map (gammaBlock (split i).1) : Matrix 4 K) (split i).2 (split j).2 else 0) = gamma rho by
    rwa [E] at G
  funext i j
  have H := gamma_block_entries (split i).1 (split j).1 (split i).2 (split j).2
  have hi := place_split i.1 i.2
  have hj := place_split j.1 j.2
  change gamma rhoR (place (split i)) (place (split j)) = _ at H
  rw [hi,hj] at H
  change _ = cast (gamma rhoR i j)
  rw [H]
  split
  · rfl
  · exact cast_zero.symm

theorem rho_ppt [Hermitian K] [IsCharP K 0] : IsPPT (rho (K:=K)) :=
  ⟨rho_positive,gamma_positive⟩

private theorem block_reindex :
    (F44.items.map place).Perm F44.items := by
  have H : (F44.items.map place).Nodup := by decide +kernel
  have G : F44.items.Nodup := by decide +kernel
  apply (List.perm_ext_iff_of_nodup H G).mpr
  intro i
  exact ⟨fun _ => F44.covers i,
    fun _ => List.mem_map.mpr ⟨split i,F44.covers _,place_split i.1 i.2⟩⟩

private theorem gamma_reindexed [IsCharP K 0] :
     gamma (rho (K:=K)) = (fun i j => if (split i).1=(split j).1 then
        map (gammaBlock (split i).1) (split i).2 (split j).2 else 0) := by
  funext i j
  have H := gamma_block_entries (split i).1 (split j).1 (split i).2 (split j).2
  rw [place_split i.1 i.2, place_split j.1 j.2] at H
  change Rational.cast (gamma rhoR i j) = _
  rw [H]
  split
  · rfl
  · exact cast_zero

theorem gamma_no_kernel [IsCharP K 0] : NoKernel F44 (gamma (rho (K:=K))) := by
  rw [gamma_reindexed]
  have hB (b : Fin 4) := no_kernel_of_pivots (K:=K) (gammaBlock b) (gammaBlock_pivots b)
  exact no_kernel_reindex F44 F44 place split (fun i => place_split i.1 i.2)
    (fun i => split_place i.1 i.2) block_reindex (no_kernel_block _ hB)

theorem gamma_strict [Hermitian K] [IsCharP K 0] (x : Quad → K) (hx : ∃ i, x i ≠ 0) :
    Hermitian.cone (total F44.items (fun i => bar (x i)*action F44 (gamma rho) x i)) ∧
      total F44.items (fun i => bar (x i)*action F44 (gamma rho) x i) ≠ 0 :=
  strict_of_gram F44 (gamma_positive (K:=K)) (gamma_no_kernel (K:=K)) x hx

private theorem cast_coefficient (i j : Nat) :
    (ofRat (coefficient (K:=Rat) i j) : K) = coefficient i j := by
  unfold coefficient
  split <;> first | exact (ofNat_eq _).symm | exact cast_zero

private theorem cast_perturbed [IsCharP K 0] (h : Nat → Rat) (e : Rat) (p : Quad) :
    (ofRat (perturbed h e p) : K) =
      perturbed (fun a => ofRat (h a)) (ofRat e) p := by
  unfold perturbed
  rw [ofRat_add]
  split <;> first
  | exact congrArg (fun z => ofRat (h (p.1.val+p.2.val)) + z) (ofRat_mul _ _)
  | split
    · simp only [ofRat_neg,ofRat_mul]
    · rw [show (ofRat (0:Rat) : K) = 0 from cast_zero]

private theorem cast_unnormalized [IsCharP K 0] (e : Rat) (i j : Quad) :
    (ofRat (unnormalized e i j) : K) = unnormalized (ofRat e) i j := by
  unfold unnormalized
  simp only [cast_perturbed,cast_coefficient]

private theorem rational_scale : ∀ i j k l : Fin 4, densityTrace * rhoR (i,j) (k,l) =
    unnormalized ε (i,j) (k,l) := by
  decide +kernel

theorem rho_not_schmidt_two [Hermitian K] [IsCharP K 0] : ¬ SchmidtLE 2 (rho (K:=K)) := by
  intro h
  have H := schmidt_scale densityTrace (Rat.le_of_lt densityTrace_pos) h
  have εr : (1000 : Rat) * ε = 1 := by decide +kernel
  have E := congrArg (ofRat (α:=K)) εr
  have e₁ : (ofRat (1000:Rat) : K)=1000 := (ofNat_eq 1000).symm
  have e₂ : (ofRat (1:Rat) : K)=1 := cast_one
  rw [ofRat_mul,e₁,e₂] at E
  have G := no_low_rank_ensemble (ofRat (α:=K) ε) E (bar_cast ε)
  apply G
  suffices HEq : (fun i j => (Rational.cast densityTrace : K) * rho i j) = unnormalized (ofRat ε) by
    rwa [HEq] at H
  funext i j
  change (ofRat densityTrace : K)* ofRat (rhoR i j) = unnormalized (ofRat ε) i j
  rw [← ofRat_mul,rational_scale i.1 i.2 j.1 j.2,cast_unnormalized]


private def pickRow (j : Fin 7) : Quad :=
  match j.val with
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | 3 => (0,3)
  | 4 => (1,3)
  | 5 => (2,3)
  | _ => (3,3)

private def L₀ (i : Hept) (j : Quad) : Int :=
  if i=5 then
    if j=(2,3) ∨ j=(3,2) then 1 else 0
  else if j=pickRow i then 2 else 0

private def L : Hept → Quad → Rat := fun i j => (L₀ i j : Rat)/2000

private theorem left_inverse0 : ∀ i j : Fin 7,
    mulInt F44 L₀ V₀ i j = if i=j then 2000 else 0 := by decide +kernel

private theorem left_inverse : mul F44 L V = diag 7 := by
  funext i j
  have H := congrArg (fun (t : Int) => (t : Rat)) (left_inverse0 i j)
  have e := congrFun (congrFun (mul_intCast (K:=Rat) F44 L₀ V₀) i) j
  have E : mul F44 L V i j = (mul F44 (fun i j => (L₀ i j : Rat)) V i j) / 2000 := by
    unfold mul L
    simp only [Field.div_eq_mul_inv]
    rw [← total_right]
    apply congrArg (total F44.items)
    funext a
    grind
  unfold V at E ⊢
  rw [E,← e, H]
  unfold diag
  split <;> decide +kernel

private def partner (i : Hept) : Hept := if i.val<3 then i+4 else i-4
private def Tinv (i j : Hept) : Rat :=
  if i=3 then if j=3 then (1:Rat)/100 else 0 else
    let p := partner i
    let d := T i i*T p p - T i p*T p i
    if i=j then T p p/d else if j=p then -T i p/d else 0

private def Tnorm : Matrix 7 Rat := fun i j => T i j / scaledTrace
private def TinvScaled : Matrix 7 Rat := fun i j => Tinv i j * scaledTrace

private theorem right_T_inverse : ∀ i j : Fin 7, mul F7 Tnorm TinvScaled i j = diag 7 i j := by
  decide +kernel

private def transposed (f : A → B → Rat) : B → A → Rat := fun j i => f i j

private theorem transpose_mul {A B C : Type} (F : Frame B)
    (X : A → B → Rat) (Y : B → C → Rat) :
    transposed (mul F X Y) = mul F (transposed Y) (transposed X) := by
  funext i j
  unfold transposed mul
  apply congrArg (total F.items)
  funext k
  grind

private theorem transpose_diag (n : Nat) : transposed (diag n) = diag n := by
  funext i j
  unfold transposed diag
  grind

private theorem rank_R : RankFactorRight F44 rhoR 7 := by
  refine ⟨V,mul F7 Tnorm (transposed V),L,mul F7 (transposed L) TinvScaled,?_,left_inverse,?_⟩
  · rw [← mul_assoc_rect]
    funext i j
    exact rhoR_fact i j
  · have hh : mul F44 (transposed V) (transposed L) = diag 7 := by
      rw [← transpose_mul,left_inverse,transpose_diag]
    rw [← mul_assoc_rect F7 F44 (mul F7 Tnorm (transposed V)) (transposed L) TinvScaled,
      mul_assoc_rect F44 F7 Tnorm (transposed V) (transposed L),hh,mul_assoc_rect]
    change mul F7 Tnorm (mul (Frame.fin 7) (diag 7) TinvScaled) = _
    rw [mul_diag]
    funext i j
    exact right_T_inverse i j

theorem rho_rank_seven [IsCharP K 0] : RankFactorRight F44 (rho (K:=K)) 7 := map_rank_factor F44 rank_R

/-- The basis-independent conditions on the explicit normalized state.
The rank condition includes both inverse certificates. Strict PPT
is stated by its nonzero positive quadratic form. -/
structure RankSevenState (ρ : State (Fin 4) (Fin 4) K) [Hermitian K] : Prop where
  trace_one : tr F44 ρ = 1
  ppt : IsPPT ρ
  exact_rank : RankFactorRight F44 ρ 7
  strict_pt : ∀ x : Quad → K, (∃ i, x i ≠ 0) →
    Hermitian.cone (total F44.items (fun i => bar (x i)*action F44 (gamma ρ) x i)) ∧
      total F44.items (fun i => bar (x i)*action F44 (gamma ρ) x i) ≠ 0
  no_rank_two : ¬ SchmidtLE 2 ρ

theorem rank_seven_PPT [Hermitian K] [IsCharP K 0] : RankSevenState (rho (K:=K)) :=
  ⟨normalized,rho_ppt,rho_rank_seven,gamma_strict,rho_not_schmidt_two⟩

/-- The known two-ququart upper bound is the only external theorem
needed to conclude that the Schmidt number of this state is three,
rather than only at least three. -/
theorem rank_seven_SN3 [Hermitian K] [IsCharP K 0]
    (upper : ∀ M : State (Fin 4) (Fin 4) K, IsPPT M → SchmidtLE 3 M) :
    RankSevenState (rho (K:=K)) ∧ SchmidtLE 3 (rho (K:=K)) :=
  ⟨rank_seven_PPT,upper rho rho_ppt⟩


/-- The factor maps seven coordinates linearly and injectively onto the
column space: the two matrix inverse certificates exclude a smaller
image. -/
theorem rho_range_coordinates [IsCharP K 0] :
    ∃ U : Quad → Fin 7 → K,
      Function.Injective (rectAct F7 U) ∧
        ∀ y : Quad → K, (∃ x, rectAct F44 (rho (K:=K)) x=y) ↔ ∃ z, rectAct F7 U z=y :=
  rank_factor_range F44 rho_rank_seven

end PPT.Example

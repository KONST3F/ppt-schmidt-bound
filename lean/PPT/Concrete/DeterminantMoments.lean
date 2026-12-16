import PPT.Concrete.SingleMoments

/-! The two common tilted inverse determinant moments for a spectral list. -/

namespace PPT.Concrete
open scoped BigOperators
open PPT.Analytic.DefectConcentration
noncomputable section

def tiltFactor (z : ℂ) (θ : ℝ) :=
  Real.exp (-(2*Real.cos θ*Real.sin θ*z.im))*inverseAngular z θ

def tiltProd (s : List ℂ) (θ : ℝ) :=
  ExpLog.product s (fun z => tiltFactor z θ)

def posDefects (s : List ℂ) := s.filter (fun z => decide (0 < singleDefect z))
def defectMass (s : List ℂ) := PPT.Analytic.total s singleDefect

private theorem defect_nonneg {z : ℂ} (h : Complex.normSq z ≤ 1) : 0 ≤ singleDefect z := by
  rw [singleDefect_eq]
  nlinarith [sq_nonneg z.im]

private theorem tiltFactor_zero {z : ℂ} (h : Complex.normSq z ≤ 1) (hz : singleDefect z=0)
    (θ : ℝ) : tiltFactor z θ = 1 := by
  have he := singleDefect_eq z
  have him : z.im = 0 := by
    have := sq_nonneg z.im
    rw [hz] at he
    have hs : z.im^2=0 := by nlinarith
    nlinarith
  have hn : Complex.normSq z=1 := by nlinarith
  unfold tiltFactor inverseAngular
  rw [angularDenNorm (Real.cos θ) (Real.sin θ) z (Real.cos_sq_add_sin_sq θ),him,hn]
  simp

private theorem filter_defect (s : List ℂ) (h : ∀ z ∈ s, Complex.normSq z ≤ 1) :
    defectMass (posDefects s) = defectMass s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hj := defect_nonneg (h j (by simp))
    unfold posDefects
    rw [List.filter_cons]
    by_cases hpos : 0<singleDefect j
    · rw [decide_eq_true hpos]
      change defectMass (j :: posDefects s) = defectMass (j :: s)
      unfold defectMass at hh ⊢
      rw [PPT.Analytic.total_cons,PPT.Analytic.total_cons,hh]
    · rw [decide_eq_false hpos]
      have hzero : singleDefect j=0 := le_antisymm (not_lt.mp hpos) hj
      change defectMass (posDefects s) = defectMass (j :: s)
      unfold defectMass at hh ⊢
      rwa [PPT.Analytic.total_cons,hzero,zero_add]

private theorem filter_tilt (s : List ℂ) (h : ∀ z ∈ s, Complex.normSq z ≤ 1) (θ : ℝ) :
    tiltProd (posDefects s) θ = tiltProd s θ := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    unfold posDefects
    rw [List.filter_cons]
    by_cases hpos : 0<singleDefect j
    · rw [decide_eq_true hpos]
      change tiltFactor j θ * tiltProd (posDefects s) θ = tiltFactor j θ * tiltProd s θ
      rw [hh]
    · rw [decide_eq_false hpos]
      have hzero : singleDefect j=0 :=
        le_antisymm (not_lt.mp hpos) (defect_nonneg (h j (by simp)))
      have ht := tiltFactor_zero (h j (by simp)) hzero θ
      change tiltProd (posDefects s) θ = tiltFactor j θ * tiltProd s θ
      rw [ht,one_mul,hh]

private theorem defects_le (s : List ℂ) (h : ∀ z ∈ s, Complex.normSq z ≤ 1) {z : ℂ}
    (hz : z ∈ s) : singleDefect z ≤ defectMass s :=
  PPT.Analytic.each_le_total s (fun j hj => defect_nonneg (h j hj)) hz

private theorem im_signScale (δ : ℝ) (z : ℂ) (_hd : 0 < singleDefect z) (hδ : 0 ≤ δ) :
    (concentrated z δ).im = Real.sqrt δ/Real.sqrt (singleDefect z)*z.im := by
  unfold concentrated
  rw [Real.sqrt_div hδ]

/-- At each pair of reflected angles, compare the product of tilted
inverse factors to a weighted sum of pairs with all defect concentrated.
This is before integrating over the circle. -/
theorem pointwise_inverse_pair (l : List ℂ) (hn : ∀ z ∈ l, Complex.normSq z ≤ 1)
    (δ : ℝ) (hδ : defectMass l = δ) (hδp : 0 < δ) (hδm : δ < 1)
    (θ : ℝ) (k : ℕ) (hk : k=1 ∨ k=2) :
    (tiltProd l θ)^k+(tiltProd l (-θ))^k ≤
      PPT.Analytic.total (posDefects l) (fun z => singleDefect z/δ*
        ((inverseAngular (concentrated z δ) θ)^k+(inverseAngular (concentrated z δ) (-θ))^k)) := by
  let s := posDefects l
  let a := Real.cos θ
  let b := Real.sin θ
  let T := Real.sqrt δ
  let d := fun z => Real.sqrt (singleDefect z)
  let p := fun z => b^2*((1-Complex.normSq z)/singleDefect z)
  let ℓ := fun z : ℂ => 2*a*b*z.im
  let w := fun z => |ℓ z|/(d z)
  let e := fun z => decide (0 ≤ ℓ z)
  have hT : 0<T := Real.sqrt_pos.mpr hδp
  have hTT : T^2 = δ := Real.sq_sqrt hδp.le
  have hlo (z : ℂ) (hz : z ∈ s) : 0<singleDefect z :=
    of_decide_eq_true (List.mem_filter.mp hz).2
  have hmem (z : ℂ) (hz : z ∈ s) : z ∈ l := (List.mem_filter.mp hz).1
  have hat (z : ℂ) (hz : z ∈ s) : 0≤p z ∧ 0≤w z ∧ 0<d z ∧ d z≤T := by
    refine ⟨?_,?_,Real.sqrt_pos.mpr (hlo z hz),Real.sqrt_le_sqrt (defects_le l hn (hmem z hz) |>.trans_eq hδ)⟩
    · exact mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr (hn z (hmem z hz))) (hlo z hz).le)
    · exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hadd (z : ℂ) (hz : z ∈ s) : (d z)^2=singleDefect z := Real.sq_sqrt (hlo z hz).le
  have hsum : PPT.Analytic.total s (fun j => (d j)^2)=T^2 := by
    rw [hTT,← hδ,← filter_defect l hn]
    exact ExpLog.total_local _ _ _ hadd
  have hTrig : a^2+b^2=1 := Real.cos_sq_add_sin_sq θ
  have href (z : ℂ) :
      2*Real.cos (-θ)*Real.sin (-θ)*z.im = -ℓ z := by
    unfold ℓ a b
    rw [Real.cos_neg,Real.sin_neg]
    ring
  have hden (z : ℂ) (hz : z ∈ s) :
      let Z := concentrated z δ
      0 < Z.re ∧
      Complex.normSq (scalarDen a b Z)=1-p z*T^2-(T/d z)*ℓ z ∧
      Complex.normSq (scalarDen a (-b) Z)=1-p z*T^2+(T/d z)*ℓ z := by
    let Z := concentrated z δ
    obtain ⟨hZ,_,_,hS,_⟩ := concentrated_spec (hlo z hz)
      ((defects_le l hn (hmem z hz)).trans_eq hδ) hδm (hn z (hmem z hz))
    refine ⟨hZ,?_⟩
    have hX : Z.im=(T/d z)*z.im := im_signScale δ z (hlo z hz) hδp.le
    have hA2 : a^2+(-b)^2=1 := by nlinarith
    rw [angularDenNorm a b Z hTrig,angularDenNorm a (-b) Z hA2,hX,hS,hTT]
    unfold p ℓ
    constructor <;> ring
  have hab (z : ℂ) (hz : z ∈ s) : w z*T=|(T/d z)*ℓ z| := by
    change |ℓ z|/d z*T=|(T/d z)*ℓ z|
    rw [show |(T/d z)*ℓ z| = |T/d z| * |ℓ z| from abs_mul _ _,
      abs_of_nonneg (div_nonneg hT.le (hat z hz).2.2.1.le)]
    ring
  have hab0 (z : ℂ) (hz : z ∈ s) : w z*d z=|ℓ z| := by
    unfold w
    exact div_mul_cancel₀ _ (hat z hz).2.2.1.ne'
  have htube (z : ℂ) (hz : z ∈ s) : plusArg (p z) (w z) T < 1 := by
    obtain ⟨hZ,hPlus,hMinus⟩ := hden z hz
    have h₁ := Complex.normSq_pos.mpr (scalarDen_ne hTrig hZ.ne')
    have h₂ := Complex.normSq_pos.mpr (scalarDen_ne (a:=a) (s:=-b)
      (by nlinarith : a^2+(-b)^2=1) hZ.ne')
    rw [hPlus] at h₁
    rw [hMinus] at h₂
    unfold plusArg
    rw [mul_comm T (w z),hab z hz]
    by_cases hs : 0 ≤ (T/d z)*ℓ z
    · rw [abs_of_nonneg hs]; linarith
    · rw [abs_of_neg (not_le.mp hs)]; linarith
  have h₁ (z : ℂ) (hz : z ∈ s) :
      ordinaryExpLog.factor (p z) (w z) (d z) (e z) = tiltFactor z θ ∧
      ordinaryExpLog.factor (p z) (w z) (d z) (!(e z)) = tiltFactor z (-θ) := by
    have hX : p z*(d z)^2 = b^2*(1-Complex.normSq z) := by
      rw [hadd z hz]
      unfold p
      field_simp [(hlo z hz).ne']
    have hv := hab0 z hz
    have hA2 : a^2+(-b)^2=1 := by nlinarith
    have hg : Complex.normSq (scalarDen (Real.cos θ) (Real.sin θ) z)=
        1-b^2*(1-Complex.normSq z)-ℓ z := angularDenNorm a b z hTrig
    have hg' : Complex.normSq (scalarDen (Real.cos (-θ)) (Real.sin (-θ)) z)=
        1-b^2*(1-Complex.normSq z)+ℓ z := by
      rw [Real.cos_neg,Real.sin_neg]
      rw [show Real.cos θ = a from rfl,show Real.sin θ=b from rfl,angularDenNorm a (-b) z hA2]
      unfold ℓ
      ring
    unfold e ExpLog.factor ordinaryExpLog tiltFactor inverseAngular
    rw [hg,hg',href]
    unfold plusArg minusArg
    simp only [hX,show d z*w z=|ℓ z| from (mul_comm _ _).trans hv]
    have hL : -(2*Real.cos θ*Real.sin θ*z.im) = -(ℓ z) := rfl
    have hr₁ : 1-(b^2*(1-Complex.normSq z)+ℓ z)=1-b^2*(1-Complex.normSq z)-ℓ z := by ring
    have hr₂ : 1-(b^2*(1-Complex.normSq z)-ℓ z)=1-b^2*(1-Complex.normSq z)+ℓ z := by ring
    rw [hL]
    by_cases h : 0 ≤ ℓ z
    · simp [h,abs_of_nonneg h,div_eq_mul_inv,hr₁,hr₂]
    · have h' := abs_of_neg (not_le.mp h)
      have hr₃ : 1-(b^2*(1-Complex.normSq z)+-(ℓ z))=1-b^2*(1-Complex.normSq z)+ℓ z := by ring
      simp [h,h',div_eq_mul_inv,hr₃]
      exact hr₁
  have h₂ (z : ℂ) (hz : z ∈ s) :
      (1/(1-plusArg (p z) (w z) T))^k+(1/(1-minusArg (p z) (w z) T))^k =
      (inverseAngular (concentrated z δ) θ)^k+(inverseAngular (concentrated z δ) (-θ))^k := by
    obtain ⟨hZ,hP,hM⟩ := hden z hz
    have hM' : Complex.normSq (scalarDen (Real.cos (-θ)) (Real.sin (-θ)) (concentrated z δ))=
        1-p z*T^2+(T/d z)*ℓ z := by
      rw [Real.cos_neg,Real.sin_neg]
      exact hM
    unfold inverseAngular
    rw [show Complex.normSq (scalarDen (Real.cos θ) (Real.sin θ) (concentrated z δ)) =
      1-p z*T^2-(T/d z)*ℓ z from hP,hM']
    unfold plusArg minusArg
    rw [mul_comm T (w z),hab z hz]
    let X := p z*T^2
    let Y := (T/d z)*ℓ z
    change (1/(1-(X+|Y|)))^k+(1/(1-(X-|Y|)))^k =
      ((1-X-Y)⁻¹)^k+((1-X+Y)⁻¹)^k
    by_cases hs : 0 ≤ Y
    · rw [abs_of_nonneg hs,show (1-(X+Y))=1-X-Y from by ring,
        show (1-(X-Y))=1-X+Y from by ring]
      simp only [one_div]
    · rw [abs_of_neg (not_le.mp hs),show (1-(X+ -Y))=1-X+Y from by ring,
        show (1-(X- -Y))=1-X-Y from by ring]
      simp only [one_div,add_comm]
  have hbound := ordinaryExpLog.moment_product orderedRealLimit ordinary_log_series s p w d e k
       hT hat hsum htube
  have hRHS :
      PPT.Analytic.total s (fun z => (d z)^2/T^2*
          ((ordinaryExpLog.factor (p z) (w z) T true)^k+
           (ordinaryExpLog.factor (p z) (w z) T false)^k)) ≤
      PPT.Analytic.total s (fun z => singleDefect z/δ*
        ((inverseAngular (concentrated z δ) θ)^k+(inverseAngular (concentrated z δ) (-θ))^k)) := by
    apply PPT.Analytic.total_mono
    intro z hz
    rw [hadd z hz,hTT]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (hlo z hz).le hδp.le)
    rw [← h₂ z hz]
    exact ordinaryExpLog.plain_after_pair exp_geometric (hat z hz).1 (hat z hz).2.1 hT.le (htube z hz) k hk
  apply le_trans _ hRHS
  have prod_pow (j : List ℂ) (f : ℂ→ℝ) :
      (ExpLog.product j f)^k=ExpLog.product j (fun z => (f z)^k) := by
    induction j with
    | nil => simp [ExpLog.product]
    | cons i j ih =>
      change (f i*ExpLog.product j f)^k=(f i)^k*ExpLog.product j (fun z => (f z)^k)
      rw [mul_pow,ih]
  rw [← filter_tilt l hn θ,← filter_tilt l hn (-θ)]
  unfold tiltProd
  rw [prod_pow,prod_pow]
  have hE₁ := ExpLog.product_local s
    (fun z => (ordinaryExpLog.factor (p z) (w z) (d z) (e z))^k)
    (fun z => (tiltFactor z θ)^k)
    (fun z hz => congrArg (fun x : ℝ => x^k) (h₁ z hz).1)
  have hE₂ := ExpLog.product_local s
    (fun z => (ordinaryExpLog.factor (p z) (w z) (d z) (!(e z)))^k)
    (fun z => (tiltFactor z (-θ))^k)
    (fun z hz => congrArg (fun x : ℝ => x^k) (h₁ z hz).2)
  simpa only [hE₁,hE₂] using hbound

theorem tiltFactor_continuous (z : ℂ) (hx : z.re ≠ 0) : Continuous (tiltFactor z) := by
  unfold tiltFactor
  exact (by fun_prop : Continuous (fun t => Real.exp (-(2*Real.cos t*Real.sin t*z.im)))).mul
    (inverseAngular_continuous z hx)

theorem tiltProd_continuous (s : List ℂ) (hr : ∀ z ∈ s, z.re ≠ 0) :
    Continuous (tiltProd s) := by
  induction s with
  | nil => exact continuous_const
  | cons z s ih =>
    exact (tiltFactor_continuous z (hr z (by simp))).mul
      (ih (fun u hu => hr u (List.mem_cons_of_mem _ hu)))

theorem avgReal_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avgReal (fun t => f t+g t) = avgReal f+avgReal g := by
  unfold avgReal
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),_root_.mul_add]

theorem avgReal_scale (c : ℝ) (f : ℝ → ℝ) :
    avgReal (fun t => c*f t) = c*avgReal f := by
  unfold avgReal
  rw [intervalIntegral.integral_const_mul]
  ring

theorem avgReal_total {α : Type*} (s : List α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    avgReal (fun t => PPT.Analytic.total s (fun i => f i t)) =
      PPT.Analytic.total s (fun i => avgReal (f i)) := by
  have hc : ∀ (s : List α), (∀ i ∈ s, Continuous (f i)) →
      Continuous (fun t => PPT.Analytic.total s (fun i => f i t)) := by
    intro l hl
    induction l with
    | nil => exact continuous_const
    | cons i l ih =>
      exact (hl i (by simp)).add (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))
  induction s with
  | nil =>
    change avgReal (fun _ => 0) = 0
    simp [avgReal]
  | cons i s ih =>
    have hrest := fun j hj => hf j (List.mem_cons_of_mem _ hj)
    change avgReal (fun t => f i t + PPT.Analytic.total s (fun j => f j t)) =
      avgReal (f i) + PPT.Analytic.total s (fun j => avgReal (f j))
    rw [avgReal_add (hf i (by simp)) (hc s hrest), ih hrest]

private theorem continuous_total {α : Type*} (s : List α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => PPT.Analytic.total s (fun i => f i t)) := by
  induction s with
  | nil => exact continuous_const
  | cons i s ih =>
    exact (hf i (by simp)).add (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)))

/-- An abstract bound on the angular moment follows from the same
bound on each concentrated angular moment. -/
theorem inverse_moment_from_concentrated (l : List ℂ)
    (hn : ∀ z ∈ l, Complex.normSq z ≤ 1) (hr : ∀ z ∈ l, z.re ≠ 0)
    {δ : ℝ} (hδ : defectMass l=δ) (hδp : 0<δ) (hδm : δ<1)
    (k : ℕ) (hk : k=1 ∨ k=2) (B : ℝ)
    (hB : ∀ z ∈ posDefects l,
      avgReal (fun θ => inverseAngular (concentrated z δ) θ ^ k) ≤ B) :
    avgReal (fun θ => tiltProd l θ ^ k) ≤ B := by
  let s := posDefects l
  let f := fun t => tiltProd l t ^ k
  let g := fun z t => inverseAngular (concentrated z δ) t ^ k
  let w := fun z => singleDefect z/δ
  let h := fun z t => w z*(g z t+g z (-t))
  have hf : Continuous f := (tiltProd_continuous l hr).pow k
  have hmem {z : ℂ} (hz : z ∈ s) : z ∈ l := (List.mem_filter.mp hz).1
  have hd {z : ℂ} (hz : z ∈ s) : 0<singleDefect z :=
    of_decide_eq_true (List.mem_filter.mp hz).2
  have hg (z : ℂ) (hz : z ∈ s) : Continuous (g z) := by
    have hz' := (concentrated_spec (hd hz)
      ((defects_le l hn (hmem hz)).trans_eq hδ) hδm (hn z (hmem hz))).1
    exact (inverseAngular_continuous _ hz'.ne').pow k
  have hh (z : ℂ) (hz : z ∈ s) : Continuous (h z) :=
    continuous_const.mul ((hg z hz).add ((hg z hz).comp continuous_neg))
  have H : avgReal (fun t => f t+f (-t)) ≤
      avgReal (fun t => PPT.Analytic.total s (fun z => h z t)) :=
    avgReal_mono (hf.add (hf.comp continuous_neg)) (continuous_total s h hh)
      (fun t => pointwise_inverse_pair l hn δ hδ hδp hδm t k hk)
  rw [avgReal_add (g:=fun t => f (-t)) hf (hf.comp continuous_neg),avgReal_reflect,
    avgReal_total s h hh] at H
  have hpoint (z : ℂ) (hz : z ∈ s) : avgReal (h z) ≤ w z*(B+B) := by
    change avgReal (fun t => w z*(g z t+g z (-t))) ≤ _
    rw [avgReal_scale,avgReal_add (g:=fun t => g z (-t)) (hg z hz) ((hg z hz).comp continuous_neg),avgReal_reflect]
    exact mul_le_mul_of_nonneg_left (add_le_add (hB z hz) (hB z hz))
      (div_nonneg (hd hz).le hδp.le)
  have hsum : PPT.Analytic.total s w=1 := by
    change PPT.Analytic.total s (fun z => singleDefect z/δ)=1
    have P := fun z : ℂ => show singleDefect z/δ=δ⁻¹*singleDefect z by ring
    simp_rw [P]
    rw [PPT.Analytic.total_scale]
    change δ⁻¹*defectMass (posDefects l)=1
    rw [filter_defect l hn,hδ,inv_mul_cancel₀ hδp.ne']
  have L := le_trans H (PPT.Analytic.total_mono s hpoint)
  have hc : (fun z => w z*(B+B)) = (fun z => (B+B)*w z) := funext (fun z => mul_comm _ _)
  rw [hc,PPT.Analytic.total_scale,hsum,mul_one] at L
  change avgReal f ≤ B
  linarith

private theorem tiltProd_zero_defect (s : List ℂ) (hn : ∀ z ∈ s, Complex.normSq z ≤ 1)
    (h : defectMass s=0) (θ : ℝ) : tiltProd s θ=1 := by
  have he (z : ℂ) (hz : z ∈ s) : singleDefect z=0 :=
    le_antisymm ((defects_le s hn hz).trans_eq h) (defect_nonneg (hn z hz))
  have hp := ExpLog.product_local s (fun z => tiltFactor z θ) (fun _ => 1)
    (fun z hz => tiltFactor_zero (hn z hz) (he z hz) θ)
  change tiltProd s θ = _ at hp
  rw [hp]
  clear hp he hn h
  induction s with
  | nil => rfl
  | cons z s ih =>
    change 1*ExpLog.product s (fun _ => 1) = 1
    rw [one_mul,ih]

theorem defectMass_nonneg (s : List ℂ) (hn : ∀ z ∈ s, Complex.normSq z ≤ 1) :
    0 ≤ defectMass s := by
  induction s with
  | nil => exact le_rfl
  | cons z s ih =>
    change 0 ≤ singleDefect z + defectMass s
    exact add_nonneg (defect_nonneg (hn z (by simp)))
      (ih (fun u hu => hn u (List.mem_cons_of_mem _ hu)))

/-- The common angular inverse determinant envelopes (8), for the
actual complex spectral list and scalar tilt that removes its mean phase. -/
theorem tiltProd_moments (l : List ℂ) (hn : ∀ z ∈ l, Complex.normSq z ≤ 1)
    (hr : ∀ z ∈ l, z.re ≠ 0) {δ : ℝ} (hδ : defectMass l=δ) (hδm : δ<1) :
    let x := Real.sqrt (1-δ)
    avgReal (tiltProd l) ≤ 1/x ∧
      avgReal (fun θ => tiltProd l θ ^ 2) ≤ (2-δ)/(2*x^3) := by
  let x := Real.sqrt (1-δ)
  have hx : 0<x := Real.sqrt_pos.mpr (by linarith)
  have hd0 : 0≤δ := (defectMass_nonneg l hn).trans_eq hδ
  by_cases h : δ=0
  · have hh := tiltProd_zero_defect l hn (hδ.trans h)
    rw [funext hh]
    norm_num [x,h,avgReal_one]
  · have hδp : 0<δ := lt_of_le_of_ne hd0 (Ne.symm h)
    have hC (z : ℂ) (hz : z ∈ posDefects l) :
        x * avgReal (inverseAngular (concentrated z δ)) ≤ 1 ∧
        avgReal (fun t => inverseAngular (concentrated z δ) t ^ 2) ≤ (2-δ)/(2*x^3) := by
      have hh := List.mem_filter.mp hz
      exact concentrated_moments (of_decide_eq_true hh.2)
        ((defects_le l hn hh.1).trans_eq hδ) hδm (hn z hh.1)
    constructor
    · simpa only [pow_one] using inverse_moment_from_concentrated l hn hr hδ hδp hδm 1
        (Or.inl rfl) (1/x) (fun z hz => by
          simp only [pow_one]
          exact (le_div_iff₀ hx).mpr (by simpa only [mul_comm] using (hC z hz).1))
    · exact inverse_moment_from_concentrated l hn hr hδ hδp hδm 2 (Or.inr rfl) _
        (fun z hz => (hC z hz).2)

end
end PPT.Concrete


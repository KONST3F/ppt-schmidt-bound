import PPT.Concrete.Scalars
import PPT.Finite.SpectralPressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace PPT.Concrete
open Real Set
open PPT.Finite

noncomputable section

def modeX (l h : ℝ) := 1-(l+h)/2
def modeN (l h : ℝ) := (2*l-2*h+h^2)*(2-h)
def modeSquare (l h : ℝ) := (modeN l h)^2/(4*(modeX l h)^3)
def modeZero (l : ℝ) := 2*l/((1-l/2)*Real.sqrt (1-l/2))
def modeDiag (l : ℝ) := l^2*moment (1-l) (Real.sqrt (1-l))

theorem modeX_pos {l h : ℝ} (hl : l<1) (hh : h≤l) : 0< modeX l h := by
  unfold modeX
  linarith

theorem modeN_nn {l h : ℝ} (hl : l<1) (hh : h≤l) : 0≤ modeN l h := by
  unfold modeN
  exact mul_nonneg (by nlinarith [sq_nonneg h]) (by linarith)

theorem modeSquare_derivative (l h : ℝ) (hx : 0<modeX l h) :
    HasDerivAt (modeSquare l)
      ((modeN l h)*(2*l+h-2)*(2*l+3*h^2-10*h+8)/(8*(modeX l h)^4)) h := by
  have hh := hasDerivAt_id' h
  have hN : HasDerivAt (modeN l) ((-2+2*h)*(2-h) - (2*l-2*h+h^2)) h := by
    unfold modeN
    have hu := ((((hh.const_mul 2).const_sub (2*l)).add (hh.pow 2)).mul (hh.const_sub 2))
    convert hu using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  have hX : HasDerivAt (modeX l) (-1/2) h := by
    unfold modeX
    convert (((hh.const_add l).div_const 2).const_sub 1) using 1
    norm_num
  have hp := (hX.pow 3).const_mul 4
  have hq := (hN.pow 2).div hp (mul_ne_zero (by norm_num) (pow_ne_zero _ hx.ne'))
  convert hq using 1
  · rfl
  · simp only [Pi.pow_apply, show 2-1=1 by decide,show 3-1=2 by decide,
      Nat.cast_ofNat,pow_one]
    unfold modeN modeX
    field_simp [show (1-(l+h)/2:ℝ)≠0 from hx.ne']
    ring

theorem modeDerivative_sign {l h : ℝ} (hl : l<1) (_hh : 0≤h) (hlh : h≤l) :
    (2*l+h≤2 → deriv (modeSquare l) h ≤ 0) ∧
    (2≤2*l+h → 0 ≤ deriv (modeSquare l) h) := by
  rw [(modeSquare_derivative l h (modeX_pos hl hlh)).deriv]
  have hv : 0≤2*l+3*h^2-10*h+8 := by
    nlinarith [mul_nonneg (show 0≤1-h by linarith) (show 0≤7-3*h by linarith)]
  constructor
  · intro hn
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (modeN_nn hl hlh) (by linarith)) hv)
      (by positivity)
  · intro hp
    exact div_nonneg
      (mul_nonneg (mul_nonneg (modeN_nn hl hlh) (by linarith)) hv) (by positivity)

theorem modeSquare_endpoint {l h : ℝ} (hl : l<1) (hh : 0≤h) (hle : h≤l) :
    modeSquare l h ≤ modeSquare l 0 ∨ modeSquare l h ≤ modeSquare l l := by
  have hd (t) (ht : t∈Icc 0 l) := (modeSquare_derivative l t (modeX_pos hl ht.2)).differentiableAt
  by_cases hb : 2*l+h≤2
  · left
    have hm : AntitoneOn (modeSquare l) (Icc 0 h) := antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun t ht=>(hd t ⟨ht.1,ht.2.trans hle⟩).continuousAt.continuousWithinAt)
      (fun t ht=> (hd t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hle⟩).differentiableWithinAt)
      (fun t ht => (modeDerivative_sign hl (interior_subset ht).1 ((interior_subset ht).2.trans hle)).1
        (by linarith [(interior_subset ht).2]))
    exact hm ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩ hh
  · right
    have hm : MonotoneOn (modeSquare l) (Icc h l) := monotoneOn_of_deriv_nonneg (convex_Icc h l)
      (fun t ht=>(hd t ⟨hh.trans ht.1,ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht=> (hd t ⟨hh.trans (interior_subset ht).1,(interior_subset ht).2⟩).differentiableWithinAt)
      (fun t ht => (modeDerivative_sign hl (hh.trans (interior_subset ht).1) (interior_subset ht).2).2
        (by linarith [(interior_subset ht).1]))
    exact hm ⟨le_rfl,hle⟩ ⟨hle,le_rfl⟩ hle

theorem modeSquare_root_formula {x : ℝ} (hx : 0≤x) (y : ℝ) :
    (y/(2*x*Real.sqrt x))^2 = y^2/(4*x^3) := by
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hx]
  ring

theorem modeZero_eq {l : ℝ} (hl : l<1) : modeSquare l 0=(modeZero l)^2 := by
  have hx : 0≤1-l/2 := by linarith
  have hd : modeZero l = modeN l 0 / (2*(1-l/2)*Real.sqrt (1-l/2)) := by
    unfold modeZero modeN
    have hn : Real.sqrt (1-l/2)≠0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp
    ring
  rw [hd,modeSquare_root_formula hx,modeSquare,modeX,add_zero]

theorem modeDiag_eq {l : ℝ} (hl : l<1) : modeSquare l l=(modeDiag l)^2 := by
  have hx : 0≤1-l := by linarith
  have hd : modeDiag l = modeN l l / (2*(1-l)*Real.sqrt (1-l)) := by
    unfold modeDiag modeN moment
    field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr hl)).ne',sub_ne_zero.mpr hl.ne']
    ring
  rw [hd,modeSquare_root_formula hx,modeSquare,modeX,show (l+l)/2=l by ring]

theorem modeSquare_readout {l h t b : ℝ} (hl : l<1) (H : PPT.Analytic.Mode l h t b) :
    (b^2)^2=modeSquare l h := by
  obtain ⟨hl0,hh,hh',ht,ht2,hb,hm⟩ := H
  have hx := modeX_pos hl hh'
  have he : t^2=modeX l h := by unfold modeX; linarith
  have hsq := congrArg (fun x : ℝ => x^2) hm
  change (2*t^3*b^2)^2=(modeN l h)^2 at hsq
  rw [modeSquare,eq_div_iff (by positivity)]
  calc
    _ = (2*t^3*b^2)^2 := by rw [← he]; ring
    _ = _ := hsq

theorem mode_endpoint {l h t b : ℝ} (hl : l<1) (H : PPT.Analytic.Mode l h t b) :
    b^2≤modeZero l ∨ b^2≤modeDiag l := by
  have hnn := H.1
  have h0 : 0≤modeZero l := by
    unfold modeZero
    have hc : 0 < 1-l/2 := by linarith
    positivity
  have h1 : 0≤modeDiag l := by
    unfold modeDiag moment
    have hc : 0<1-l := sub_pos.mpr hl
    positivity
  have hs := modeSquare_readout hl H
  obtain hg | hg := modeSquare_endpoint hl H.2.1 H.2.2.1
  · left
    rw [← hs,modeZero_eq hl] at hg
    exact le_of_sq_le_sq hg h0
  · right
    rw [← hs,modeDiag_eq hl] at hg
    exact le_of_sq_le_sq hg h1

theorem modeZero_mono {l d : ℝ} (hl : 0≤l) (hd : l≤d) (hd1 : d<1) :
    modeZero l ≤ modeZero d := by
  unfold modeZero
  have hp : 0 < 1-d/2 := by linarith
  have ht : 1-d/2 ≤ 1-l/2 := by linarith
  calc
    _ ≤ 2*d/((1-l/2)*Real.sqrt (1-l/2)) := by
      exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    _ ≤ _ := by
      exact div_le_div_of_nonneg_left (by linarith [hl.trans hd]) (by positivity)
        (mul_le_mul ht (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _) (hp.le.trans ht))

theorem modeZero_ratio {l d : ℝ} (hl : 0≤l) (hd : l≤d) (hd1 : d<1) :
    modeZero l ≤ 2*l/((1-d/2)*Real.sqrt (1-d/2)) := by
  unfold modeZero
  have hp : 0 < 1-d/2 := by linarith
  have ht : 1-d/2 ≤ 1-l/2 := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul ht (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _) (by linarith))

theorem modeDiag_convenient {l : ℝ} (hl : l<1) :
    modeDiag l = (l^2/2)*(1/((1-l)*Real.sqrt (1-l))+1/Real.sqrt (1-l)) := by
  unfold modeDiag moment
  field_simp [sub_ne_zero.mpr hl.ne',(Real.sqrt_pos.mpr (sub_pos.mpr hl)).ne']

theorem modeDiag_mono {l d : ℝ} (hl : 0≤l) (hd : l≤d) (hd1 : d<1) :
    modeDiag l≤modeDiag d := by
  rw [modeDiag_convenient (hd.trans_lt hd1),modeDiag_convenient hd1]
  have hp : 0<1-d := sub_pos.mpr hd1
  have hq : 1-d ≤ 1-l := by linarith
  have hpl := hp.trans_le hq
  gcongr

theorem modeDiag_le_modeZero {l : ℝ} (hl : 0≤l) (hl1 : l≤2/3) :
    modeDiag l≤modeZero l := by
  let A := 1-l
  let B := 1-l/2
  have ha : 0<A := by unfold A; linarith
  have hb : 0<B := by unfold B; linarith
  have hB1 : B≤1 := by unfold B; linarith
  have hB3 : B^3≤A := by
    unfold B A
    nlinarith [mul_nonneg hl (sq_nonneg l),
      mul_nonneg hl (show 0≤4-6*l by linarith)]
  have hB5 : B^5≤A := by
    rw [show (5:Nat)=3+2 by decide,pow_add]
    calc
      _ ≤ B^3*1 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hB1)]) (by positivity)
      _ ≤ _ := by simpa using hB3
  have hL : l≤2*A := by unfold A; linarith
  have hZnn : 0≤modeZero l := by
    unfold modeZero
    change 0≤2*l/(B*Real.sqrt B)
    positivity
  apply le_of_sq_le_sq _ hZnn
  have hdiag : (modeDiag l)^2=l^4*B^2/A^3 := by
    unfold modeDiag moment
    change (l^2*((1+A)/(2*A*Real.sqrt A)))^2=_
    rw [mul_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt ha.le]
    have hAB : 1+A=2*B := by unfold A B; ring
    rw [hAB]
    field_simp
  have hzero : (modeZero l)^2=4*l^2/B^3 := by
    unfold modeZero
    change (2*l/(B*Real.sqrt B))^2 = _
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hb.le]
    ring
  rw [hdiag,hzero, div_le_div_iff₀ (by positivity) (by positivity)]
  have hx : l^2≤4*A^2 := by
    have := pow_le_pow_left₀ hl hL 2
    nlinarith
  have hh := mul_le_mul hB5 hx (sq_nonneg l) ha.le
  have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg l)
  have hc : B^5=B^2*B^3 := by ring
  rw [hc] at hm
  nlinarith only [hm]

theorem mode_small_exact {l h t b d : ℝ} (H : PPT.Analytic.Mode l h t b)
    (hld : l≤d) (hd : d≤2/3) :
    b^2≤2*l/((1-d/2)*Real.sqrt (1-d/2)) := by
  have hz := modeZero_ratio H.1 hld (by linarith)
  obtain h | h := mode_endpoint (by linarith : l<1) H
  · exact h.trans hz
  · exact h.trans ((modeDiag_le_modeZero H.1 (hld.trans hd)).trans hz)

theorem mode_vertex_bound {l h t b d : ℝ} (H : PPT.Analytic.Mode l h t b)
    (hld : l≤d) (hd : d<1) :
    b^2≤vertex d (moment (1-d) (Real.sqrt (1-d))) := by
  obtain h | h := mode_endpoint (hld.trans_lt hd) H
  · have hmax : modeZero d ≤ larger (d*d*moment (1-d) (Real.sqrt (1-d))) (modeZero d) := by
      unfold larger
      split <;> linarith
    exact h.trans ((modeZero_mono H.1 hld hd).trans hmax)
  · exact h.trans ((modeDiag_mono H.1 hld hd).trans
      (by unfold vertex larger modeDiag; split <;> linarith))

end
end PPT.Concrete

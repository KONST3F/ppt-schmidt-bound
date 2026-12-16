import PPT.RankSplit.Support

/-! An actual line through the interior of both supported PSD cones meets
singular endpoints on both sides. -/
namespace PPT.RankSplit
open Matrix Set Metric
open scoped BigOperators ComplexOrder ComplexConjugate Topology

noncomputable section

variable {r s : Nat}

def onLine (D X : CMat (Fin r)) (t : ℝ) : CMat (Fin r) := D+t • X

theorem on_line_continuous (D X : CMat (Fin r)) : Continuous (onLine D X) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem on_line_adjoint {D X : CMat (Fin r)} (hd : D.IsHermitian) (hx : X.IsHermitian) (t : ℝ) :
    (onLine D X t).IsHermitian := by
  change (D+t • X)ᴴ = D+t • X
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,hd,hx]

theorem quad_re_on_line (D X : CMat (Fin r)) (t : ℝ) (v : Fin r → ℂ) :
    PPT.Concrete.quadRe (onLine D X t) v = PPT.Concrete.quadRe D v+t*PPT.Concrete.quadRe X v := by
  unfold PPT.Concrete.quadRe onLine
  rw [Matrix.add_mulVec, Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,Complex.add_re]
  change _ + ((t:ℂ)*(star v ⬝ᵥ X*ᵥ v)).re = _
  simp [Complex.mul_re]

theorem psd_iff_quad_re {D : CMat (Fin r)} (hd : D.IsHermitian) :
    D.PosSemidef ↔ ∀ v, 0 ≤ PPT.Concrete.quadRe D v := by
  constructor
  · intro h v
    exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hd
    intro v
    exact Complex.nonneg_iff.mpr ⟨h v,(hd.im_star_dotProduct_mulVec_self v).symm⟩

theorem on_line_psd_closed {D X : CMat (Fin r)} (hd : D.IsHermitian) (hx : X.IsHermitian) :
    IsClosed {t : ℝ | (onLine D X t).PosSemidef} := by
  have E : {t : ℝ | (onLine D X t).PosSemidef} =
      ⋂ v : Fin r → ℂ, {t : ℝ | 0 ≤ PPT.Concrete.quadRe D v + t*PPT.Concrete.quadRe X v} := by
    ext t
    simp only [Set.mem_ofPred,mem_iInter,psd_iff_quad_re (on_line_adjoint hd hx t),quad_re_on_line]
  rw [E]
  apply isClosed_iInter
  intro v
  exact isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))

theorem nonzero_trace_zero_has_both_signs {X : CMat (Fin r)} (hX : X.IsHermitian)
    (htr : X.trace=0) (hn : X≠0) :
    (∃ v, 0<PPT.Concrete.quadRe X v) ∧ (∃ v, PPT.Concrete.quadRe X v<0) := by
  have hnP : ¬ X.PosSemidef := fun h => hn (h.trace_eq_zero_iff.mp htr)
  have hnN : ¬ (-X).PosSemidef := by
    intro h
    have H := h.trace_eq_zero_iff.mp (by rw [Matrix.trace_neg,htr,neg_zero])
    exact hn (neg_eq_zero.mp H)
  have ng : ∃ v, PPT.Concrete.quadRe X v<0 := by
    by_contra! h
    exact hnP ((psd_iff_quad_re hX).mpr h)
  have pg : ∃ v, 0<PPT.Concrete.quadRe X v := by
    by_contra! h
    apply hnN ((psd_iff_quad_re hX.neg).mpr _)
    intro v
    have H : PPT.Concrete.quadRe (-X) v = -PPT.Concrete.quadRe X v := by
      simp [PPT.Concrete.quadRe,Matrix.neg_mulVec,dotProduct_neg,Complex.neg_re]
    rw [H]
    exact neg_nonneg.mpr (h v)
  exact ⟨pg,ng⟩

theorem compact_boundary_sides {C U : Set ℝ} (hC : IsCompact C) (hU : IsOpen U) (hsub : U ⊆ C)
    (h0 : (0:ℝ) ∈ U) : ∃ a b : ℝ, a<0 ∧ 0<b ∧ a∈C ∧ b∈C ∧ a∉U ∧ b∉U := by
  obtain ⟨a,ha,hm⟩ := hC.exists_isMinOn ⟨0,hsub h0⟩ (continuous_id.continuousOn)
  obtain ⟨b,hb,hM⟩ := hC.exists_isMaxOn ⟨0,hsub h0⟩ (continuous_id.continuousOn)
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hU (0:ℝ) h0
  have hn : (-e/2:ℝ) ∈ U := by
    apply hball
    change dist (-e/2) 0 < e
    rw [Real.dist_eq,sub_zero, abs_of_nonpos (by linarith)]
    linarith
  have hp : (e/2:ℝ) ∈ U := by
    apply hball
    change dist (e/2) 0 < e
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith)]
    linarith
  refine ⟨a,b, (hm (hsub hn)).trans_lt (by change -e/2<0; linarith),
    lt_of_lt_of_le (by change 0<e/2; linarith) (hM (hsub hp)),ha,hb,?_ ,?_⟩
  · intro au
    obtain ⟨f,hf,ball⟩ := Metric.isOpen_iff.mp hU a au
    have mem : a-f/2 ∈ U := by
      apply ball
      change dist (a-f/2) a < f
      rw [Real.dist_eq,show a-f/2-a= -f/2 by ring,abs_of_nonpos (by linarith)]
      linarith
    have h := hm (hsub mem)
    change a ≤ a-f/2 at h
    linarith
  · intro bu
    obtain ⟨f,hf,ball⟩ := Metric.isOpen_iff.mp hU b bu
    have mem : b+f/2 ∈ U := by
      apply ball
      change dist (b+f/2) b < f
      rw [Real.dist_eq,show b+f/2-b=f/2 by ring,abs_of_nonneg (by linarith)]
      linarith
    have h := hM (hsub mem)
    change b+f/2 ≤ b at h
    linarith

def validLine (D X : CMat (Fin r)) (S Y : CMat (Fin s)) (t : ℝ) : Prop :=
  (onLine D X t).PosSemidef ∧ (onLine S Y t).PosSemidef

def strictLine (D X : CMat (Fin r)) (S Y : CMat (Fin s)) (t : ℝ) : Prop :=
  (onLine D X t).PosDef ∧ (onLine S Y t).PosDef

set_option maxHeartbeats 650000 in
theorem supported_line_endpoints {D X : CMat (Fin r)} {S Y : CMat (Fin s)}
    (hd : D.PosDef) (hs : S.PosDef) (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hz : X.trace=0) (hn : X≠0) :
    ∃ a b : ℝ, a<0 ∧ 0<b ∧ validLine D X S Y a ∧ validLine D X S Y b ∧
      ¬ strictLine D X S Y a ∧ ¬ strictLine D X S Y b := by
  let C := {t : ℝ | validLine D X S Y t}
  have hc : IsClosed C := (on_line_psd_closed hd.isHermitian hx).inter (on_line_psd_closed hs.isHermitian hy)
  obtain ⟨⟨up,hup⟩,⟨dn,hdn⟩⟩ := nonzero_trace_zero_has_both_signs hx hz hn
  let lo := -PPT.Concrete.quadRe D up / PPT.Concrete.quadRe X up
  let hi := PPT.Concrete.quadRe D dn / (-PPT.Concrete.quadRe X dn)
  have hC : IsCompact C := by
    refine (isCompact_Icc (a:=lo) (b:=hi)).of_isClosed_subset hc ?_
    intro t ht
    have h1 := (psd_iff_quad_re (on_line_adjoint hd.isHermitian hx t)).mp ht.1 up
    have h2 := (psd_iff_quad_re (on_line_adjoint hd.isHermitian hx t)).mp ht.1 dn
    rw [quad_re_on_line] at h1 h2
    exact ⟨(div_le_iff₀ hup).mpr (by linarith), (le_div_iff₀ (neg_pos.mpr hdn)).mpr (by linarith)⟩
  let U := {t : ℝ | strictLine D X S Y t}
  have sub : U ⊆ C := fun _ h => ⟨h.1.posSemidef,h.2.posSemidef⟩
  have mem0 : (0:ℝ) ∈ U := by
    change (onLine D X 0).PosDef ∧ (onLine S Y 0).PosDef
    simpa [onLine] using And.intro hd hs
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨V,hV,htV,hsubV⟩ := PPT.Concrete.posDef_open_family (onLine D X)
      (on_line_continuous ..) (on_line_adjoint hd.isHermitian hx) t ht.1
    obtain ⟨W,hW,htW,hsubW⟩ := PPT.Concrete.posDef_open_family (onLine S Y)
      (on_line_continuous ..) (on_line_adjoint hs.isHermitian hy) t ht.2
    exact Filter.mem_of_superset ((hV.inter hW).mem_nhds ⟨htV,htW⟩)
      (fun z hz => ⟨hsubV z hz.1,hsubW z hz.2⟩)
  exact compact_boundary_sides hC ho sub mem0

end
end PPT.RankSplit

import PPT.Four.AngularCoordinates
import PPT.Four.AngularJacobian
import PPT.Four.AngularMeasure

/-! The volume determinant of the ordered radial and phase-difference rows. -/
namespace PPT.Four.AngularDeterminant

open PPT.Four.AngularCoordinates PPT.Four.AngularJacobian
open scoped BigOperators
noncomputable section

def evalPhase {n : Nat} (j : Fin (n+1)) : Module.Dual ℝ (Factor n) :=
  (LinearMap.proj j).comp (LinearMap.snd _ _ _)

def previous {n : Nat} (j : Fin (n+1)) : Fin (n+1) := ⟨j.val-1, by omega⟩

def phaseRow {n : Nat} (j : Fin (n+1)) : Module.Dual ℝ (Factor n) :=
  if j = 0 then evalPhase j else evalPhase j-evalPhase (previous j)

def radialRow {n : Nat} (t : Fin n → ℝ) (i : Fin n) : Module.Dual ℝ (Factor n) :=
  (derivative t (i.val+1)).toLinearMap.comp (LinearMap.fst _ _ _)

def factorRow {n : Nat} (t : Fin n → ℝ) : Slots n → Module.Dual ℝ (Factor n) :=
  Sum.elim (radialRow t) phaseRow

def factorDirection {n : Nat} : Slots n → Factor n :=
  Sum.elim (fun i => (Pi.single i 1,0)) (fun j => (0,Pi.single j 1))

@[simp] theorem phaseRow_zero {n : Nat} :
    phaseRow (0 : Fin (n+1)) = evalPhase 0 := by simp [phaseRow]

@[simp] theorem phaseRow_succ {n : Nat} (j : Fin n) :
    phaseRow j.succ = evalPhase j.succ-evalPhase j.castSucc := by
  have he : previous j.succ = j.castSucc := Fin.ext (by simp [previous])
  simp [phaseRow,Fin.succ_ne_zero,he]

@[simp] theorem radialRow_apply {n : Nat} (t : Fin n → ℝ) (i : Fin n) (v : Factor n) :
    radialRow t i v = derivative t (i.val+1) v.1 := rfl

@[simp] theorem evalPhase_apply {n : Nat} (j : Fin (n+1)) (v : Factor n) :
    evalPhase j v = v.2 j := rfl

def factorEval {n : Nat} (t : Fin n → ℝ) : Matrix (Slots n) (Slots n) ℝ :=
  Matrix.of (fun i j => factorRow t i (factorDirection j))

@[simp] theorem factorEval_rr {n : Nat} (t : Fin n → ℝ) (i j : Fin n) :
    factorEval t (Sum.inl i) (Sum.inl j) = radialMatrix t i j := rfl

@[simp] theorem factorEval_rp {n : Nat} (t : Fin n → ℝ) (i : Fin n) (j : Fin (n+1)) :
    factorEval t (Sum.inl i) (Sum.inr j) = 0 := by
  change derivative t (i.val+1) 0 = 0
  exact map_zero _

@[simp] theorem factorEval_pr {n : Nat} (t : Fin n → ℝ) (i : Fin (n+1)) (j : Fin n) :
    factorEval t (Sum.inr i) (Sum.inl j) = 0 := by
  change phaseRow i (Pi.single j 1,0) = 0
  by_cases hi : i = 0 <;> simp [phaseRow,hi]

theorem factorEval_pp_above {n : Nat} (t : Fin n → ℝ) (i j : Fin (n+1))
    (h : i < j) : factorEval t (Sum.inr i) (Sum.inr j) = 0 := by
  have h₁ : i ≠ j := ne_of_lt h
  have h₂ : previous i ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    change i.val-1=j.val at hh
    exact (Nat.not_le_of_lt h) (by omega)
  change phaseRow i (0,Pi.single j 1) = 0
  by_cases hi : i = 0
  · subst i
    simp [phaseRow,Pi.single_eq_of_ne h₁]
  · simp [phaseRow,hi,Pi.single_eq_of_ne h₁,Pi.single_eq_of_ne h₂]

theorem factorEval_pp_diag {n : Nat} (t : Fin n → ℝ) (j : Fin (n+1)) :
    factorEval t (Sum.inr j) (Sum.inr j) = 1 := by
  change phaseRow j (0,Pi.single j 1) = 1
  by_cases hj : j = 0
  · simp [phaseRow,hj]
  · have hh : previous j ≠ j := by
      intro he
      have h := congrArg Fin.val he
      have h0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      change j.val-1=j.val at h
      omega
    simp [phaseRow,hj,Pi.single_eq_of_ne hh]

def interleavedEval {n : Nat} (t : Fin n → ℝ) : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℝ :=
  Matrix.reindex (factorIndex n) (factorIndex n) (factorEval t)

theorem interleaved_lower {n : Nat} (t : Fin n → ℝ) : (interleavedEval t).IsLowerTriangular := by
  intro i j hij
  obtain ⟨a,rfl⟩ := (factorIndex n).surjective i
  obtain ⟨b,rfl⟩ := (factorIndex n).surjective j
  simp only [interleavedEval,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases a with a|a <;> rcases b with b|b
  · have h : a.val < b.val := by
      change 2*a.val+1 < 2*b.val+1 at hij
      omega
    rw [factorEval_rr]
    exact radialMatrix_triangular t h
  · exact factorEval_rp t a b
  · exact factorEval_pr t a b
  · have h : a.val < b.val := by
      change 2*a.val < 2*b.val at hij
      omega
    exact factorEval_pp_above t a b h

theorem factorEval_det {n : Nat} (t : Fin n → ℝ) :
    (factorEval t).det = (radialMatrix t).det := by
  rw [←Matrix.det_reindex_self (factorIndex n) (factorEval t)]
  change (interleavedEval t).det = _
  rw [Matrix.det_of_isLowerTriangular _ (interleaved_lower t)]
  rw [← (factorIndex n).prod_comp (fun i => interleavedEval t i i)]
  simp only [interleavedEval,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,Fintype.prod_sum_type]
  simp_rw [factorEval_rr,factorEval_pp_diag]
  simp only [Finset.prod_const_one,mul_one]
  exact (Matrix.det_of_isLowerTriangular _ (radialMatrix_triangular t)).symm

def blockRow (p : Parameters) : ModelIndex → Module.Dual ℝ Parameters :=
  Sum.elim (fun i => (factorRow p.1.1 i).comp (LinearMap.fst _ _ _))
    (Sum.elim (fun i => (factorRow p.2.1.1 i).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)))
      (fun i => (factorRow p.2.2.1 i).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))))

def blockDirection : ModelIndex → Parameters :=
  Sum.elim (fun i => (factorDirection i,0,0))
    (Sum.elim (fun i => (0,factorDirection i,0)) (fun i => (0,0,factorDirection i)))

theorem coordDirection_index (i : ModelIndex) :
    coordDirection (index i) = blockDirection i := by
  rcases i with (i|i) | ((i|i)|(i|i)) <;>
    ext j <;> simp [coordDirection,blockDirection,factorDirection,
      leftR,leftP,midR,midP,rightR,rightP,Pi.single_apply,EmbeddingLike.apply_eq_iff_eq]

def modelRow (p : Parameters) (i : Fin 19) : Module.Dual ℝ Parameters :=
  blockRow p (index.symm i)

def modelEval (p : Parameters) : Matrix (Fin 19) (Fin 19) ℝ :=
  Matrix.of (fun i j => modelRow p i (coordDirection j))

theorem modelEval_eq_blocks (p : Parameters) :
    modelEval p = Matrix.reindex index index
      (Matrix.fromBlocks (factorEval p.1.1) 0 0
        (Matrix.fromBlocks (factorEval p.2.1.1) 0 0 (factorEval p.2.2.1))) := by
  ext i j
  obtain ⟨a,rfl⟩ := index.surjective i
  obtain ⟨b,rfl⟩ := index.surjective j
  unfold modelEval modelRow
  simp only [Matrix.of_apply,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,coordDirection_index]
  rcases a with a|(a|a) <;> rcases b with b|(b|b) <;>
    simp [blockRow,blockDirection,factorEval]

theorem modelEval_det (p : Parameters) :
    (modelEval p).det =
      (radialMatrix p.1.1).det * (radialMatrix p.2.1.1).det * (radialMatrix p.2.2.1).det := by
  rw [modelEval_eq_blocks,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁]
  simp only [factorEval_det,mul_assoc]

theorem modelEval_density (x : E) :
    (Nat.factorial 3 : ℝ) * (Nat.factorial 3 : ℝ) * (Nat.factorial 2 : ℝ) *
      (modelEval (chart x)).det = PPT.Four.AngularMeasure.modelDensity x := by
  rw [modelEval_det]
  unfold PPT.Four.AngularMeasure.modelDensity
  rw [←radialMatrix_density,←radialMatrix_density,←radialMatrix_density]
  ring

end
end PPT.Four.AngularDeterminant

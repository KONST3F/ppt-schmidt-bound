import PPT.Low.QubitMarginals
import PPT.Concrete.Filters

/-! Concrete local filtering agrees with the generic PPT/SN-preserving maps. -/
namespace PPT.Low
open Matrix
open scoped BigOperators Kronecker ComplexOrder ComplexConjugate

noncomputable section

def applyPair (G H : QubitMat) (A : PairMat) : PairMat := (G ⊗ₖ H)*A*(G ⊗ₖ H)ᴴ

def pairSwap (A : PairMat) : PairMat := PPT.swap A

theorem swap_pair_mul (A B : PairMat) : pairSwap (A*B) = pairSwap A * pairSwap B := by
  ext i j
  change (A*B) i.swap j.swap = (pairSwap A*pairSwap B) i j
  simp only [Matrix.mul_apply,pairSwap]
  exact (Equiv.sum_comp (Equiv.prodComm Bool Bool) (fun k : QubitPair => A i.swap k*B k j.swap)).symm

theorem swap_pair_ct (A : PairMat) : pairSwap Aᴴ = (pairSwap A)ᴴ := rfl

theorem swap_pair_kron (G H : QubitMat) : pairSwap (G ⊗ₖ H) = H ⊗ₖ G := by
  ext i j
  simp [pairSwap,PPT.swap,mul_comm]

theorem swap_pair_twice (A : PairMat) : pairSwap (pairSwap A)=A := by ext i j; rfl

theorem applyPair_as_local (G H : QubitMat) (A : PairMat) :
    applyPair G H A = PPT.localMap (PPT.Concrete.frameOfFintype Bool) (PPT.Concrete.frameOfFintype Bool) G H A := by
  change _ = pairSwap (PPT.Concrete.leftFilter H (pairSwap (PPT.Concrete.leftFilter G A)))
  rw [PPT.Concrete.leftFilter_congr H, swap_pair_mul,swap_pair_mul,swap_pair_ct,swap_pair_kron,swap_pair_twice]
  rw [PPT.Concrete.leftFilter_congr G]
  unfold applyPair
  let U : PairMat := G ⊗ₖ (1:QubitMat)
  let V : PairMat := (1:QubitMat) ⊗ₖ H
  have W : V*U = G ⊗ₖ H := by unfold U V; rw [← Matrix.mul_kronecker_mul,one_mul,mul_one]
  rw [← W]
  change (V*U)*A*(V*U)ᴴ = V*(U*A*Uᴴ)*Vᴴ
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

theorem applyPair_ppt (G H : QubitMat) {A : PairMat} (hA : PPT.IsPPT A) :
    PPT.IsPPT (applyPair G H A) := by
  rw [applyPair_as_local]
  exact PPT.local_ppt _ _ _ _ hA

theorem applyPair_schmidt (G H : QubitMat) {A : PairMat} {r : Nat} (hA : PPT.SchmidtLE r A) :
    PPT.SchmidtLE r (applyPair G H A) := by
  rw [applyPair_as_local]
  exact PPT.local_schmidt _ _ _ _ hA

theorem applyPair_composition (G H L R : QubitMat) (A : PairMat) :
    applyPair L R (applyPair G H A) = applyPair (L*G) (R*H) A := by
  unfold applyPair
  rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

theorem applyPair_undo {G H L R : QubitMat} (g : L*G=1) (h : R*H=1) (A : PairMat) :
    applyPair L R (applyPair G H A)=A := by
  rw [applyPair_composition,g,h,applyPair,Matrix.one_kronecker_one,Matrix.conjTranspose_one,one_mul,mul_one]

theorem squarePair_quadratic_nonneg {A : PairMat} (hA : A.PosSemidef) : QuadraticNonneg A := by
  intro x
  have t := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1
  simpa only [dotProduct,Pi.star_apply,Matrix.mulVec,Finset.mul_sum,mul_assoc] using t

theorem gramPair_hermitian (G H : QubitMat) {A : PairMat} (hA : Aᴴ=A) : (applyPair G H A)ᴴ=applyPair G H A := by
  simp only [applyPair,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hA,Matrix.mul_assoc]

theorem qubit_gamma_shift (A : PairMat) (z : ℂ) :
    PPT.Concrete.partialTranspose (A+z • (1:PairMat)) = PPT.Concrete.partialTranspose A+z • (1:PairMat) := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  simp only [PPT.Concrete.partialTranspose,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Prod.mk.injEq]
  cases i <;> cases j <;> rfl

theorem shifted_pair_ppt {A : PairMat} (hA : PPT.IsPPT A) {ε : ℝ} (he : 0 ≤ ε) :
    PPT.IsPPT (A+(ε:ℂ) • (1:PairMat)) := by
  obtain ⟨h₁,h₂⟩ := (PPT.Concrete.ppt_iff_posSemidef A).mp hA
  apply (PPT.Concrete.ppt_iff_posSemidef _).mpr
  have e : 0 ≤ (ε:ℂ) := Complex.zero_le_real.mpr he
  have hi := (Matrix.PosSemidef.one (n:=QubitPair) (R:=ℂ)).smul e
  refine ⟨h₁.add hi, ?_⟩
  rw [qubit_gamma_shift]
  exact h₂.add hi

end
end PPT.Low

import PPT.Concrete.Normalized
import PPT.Concrete.OrdinaryAngles

/-! The abstract balanced pencil evaluated on the ordinary unit circle,
with resolvent and Cayley rotation identified with native matrices. -/
namespace PPT.Concrete

open Set Matrix
open scoped BigOperators ComplexOrder ComplexConjugate
open PPT.Singular (eye)
open PPT.Trace (mul)
open PPT.Inertia (BalancedInput from_angles)
noncomputable section

variable {d : Nat}

theorem diagonal_std (z : Fin d → ℂ) :
    PPT.Bridge.Exchange.diagonal z = Matrix.diagonal z := by
  ext i j
  exact (Matrix.diagonal_apply _ _ _).symm

theorem similar_std (V W : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → ℂ) :
    (PPT.Inertia.similar V W z : Matrix (Fin d) (Fin d) ℂ) = V * Matrix.diagonal z * W := by
  let D : Matrix (Fin d) (Fin d) ℂ := PPT.Bridge.Exchange.diagonal z
  let X : Matrix (Fin d) (Fin d) ℂ := PPT.Trace.mul (PPT.Frame.fin d) D W
  have hD : D = Matrix.diagonal z := diagonal_std z
  have hX : X = D * W := mul_fin D W
  calc
    _ = V * X := mul_fin V X
    _ = _ := by rw [hX,hD,Matrix.mul_assoc]

def NormalizedPencil.balanced (P : NormalizedPencil d) (hd : 6 ≤ d) :
    BalancedInput ℂ ℝ ℝ d P.m :=
  from_angles complexCoordinates realArch complex_eigenvalue_exists P.a P.Y P.ppt P.disk hd
    P.maxWeight P.weight_one P.phase P.real P.V P.W P.z
    (by rw [mul_fin,eye_fin]; exact P.invertibleW)
    (show P.Y 0 = (PPT.Inertia.similar P.V P.W P.z : Matrix (Fin d) (Fin d) ℂ) from
      P.conjugate.trans (similar_std _ _ _).symm)
    ordinaryAngles

theorem NormalizedPencil.balanced_Y (P : NormalizedPencil d) (hd : 6 ≤ d) :
    (P.balanced hd).Y = P.Y := rfl
theorem NormalizedPencil.balanced_a (P : NormalizedPencil d) (hd : 6 ≤ d) :
    (P.balanced hd).amp = P.a := rfl
theorem NormalizedPencil.balanced_coord (P : NormalizedPencil d) (hd : 6 ≤ d) :
    (P.balanced hd).coord = complexCoordinates := rfl
theorem NormalizedPencil.balanced_mean (P : NormalizedPencil d) (hd : 6 ≤ d) :
    (P.balanced hd).E = ordinaryAverage := rfl

def NormalizedPencil.resolventNative (P : NormalizedPencil d) (hd : 6 ≤ d) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ := (P.balanced hd).A t

def NormalizedPencil.turnNative (P : NormalizedPencil d) (hd : 6 ≤ d) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ := (P.balanced hd).turn ordinaryAngles.c ordinaryAngles.q t

theorem NormalizedPencil.resolvent_diagonal (P : NormalizedPencil d) (hd : 6 ≤ d) (t : ℝ) :
    P.resolventNative hd t = P.V * Matrix.diagonal ((P.balanced hd).r t) * P.W := by
  exact ((P.balanced hd).common t).trans (similar_std _ _ _)

theorem NormalizedPencil.pencil_diagonal (P : NormalizedPencil d) (c q : ℂ) :
    c • (1 : Matrix (Fin d) (Fin d) ℂ) + q • P.Y 0 =
      P.V * Matrix.diagonal (fun i => c+q*P.z i) * P.W := by
  have he : Matrix.diagonal (fun i => c+q*P.z i) =
      c • (1 : Matrix (Fin d) (Fin d) ℂ) + q • Matrix.diagonal P.z := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp
  rw [he, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, P.invertibleV, P.conjugate]

theorem NormalizedPencil.resolvent_right_inverse (P : NormalizedPencil d) (hd : 6 ≤ d) (t : ℝ) :
    (cosAngle t • (1 : Matrix (Fin d) (Fin d) ℂ) + sinAngle t • P.Y 0) *
      P.resolventNative hd t = 1 := by
  let H := P.balanced hd
  let l := fun i => cosAngle t + sinAngle t * P.z i
  have hl (i : Fin d) : l i * H.r t i = 1 :=
    H.resolved hd ordinaryAngles.c ordinaryAngles.q ordinaryAngles.hc ordinaryAngles.hq
      ordinaryAngles.ht (fun _ _ => rfl) t i
  have hdg : Matrix.diagonal l * Matrix.diagonal (H.r t) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, show (fun i => l i * H.r t i) = fun _ => 1 from funext hl, Matrix.diagonal_one]
  rw [P.pencil_diagonal, P.resolvent_diagonal]
  change (P.V * Matrix.diagonal l * P.W) * (P.V * Matrix.diagonal (H.r t) * P.W) = 1
  calc
    (P.V * Matrix.diagonal l * P.W) * (P.V * Matrix.diagonal (H.r t) * P.W) =
        (P.V * Matrix.diagonal l) * (P.W * P.V) * Matrix.diagonal (H.r t) * P.W := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [P.invertibleW, Matrix.mul_one, Matrix.mul_assoc P.V, hdg, Matrix.mul_one, P.invertibleV]

theorem NormalizedPencil.resolvent_is_inverse (P : NormalizedPencil d) (hd : 6 ≤ d) (t : ℝ) :
    P.resolventNative hd t =
      (cosAngle t • (1 : Matrix (Fin d) (Fin d) ℂ) + sinAngle t • P.Y 0)⁻¹ := by
  let M := cosAngle t • (1 : Matrix (Fin d) (Fin d) ℂ) + sinAngle t • P.Y 0
  let R : Matrix (Fin d) (Fin d) ℂ := (P.balanced hd).A t
  have h : M * R = 1 := P.resolvent_right_inverse hd t
  have hv : IsUnit M.det := by
    have hh := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at hh
    exact .of_mul_eq_one _ hh
  change R = M⁻¹
  calc
    R = (M⁻¹*M)*R := by rw [Matrix.nonsing_inv_mul M hv, Matrix.one_mul]
    _ = M⁻¹ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

theorem NormalizedPencil.turn_eq (P : NormalizedPencil d) (hd : 6 ≤ d) (t : ℝ) :
    P.turnNative hd t =
      (sinAngle t • (1 : Matrix (Fin d) (Fin d) ℂ) + cosAngle t • P.Y 0) * P.resolventNative hd t := by
  let H := P.balanced hd
  have h : H.turn ordinaryAngles.c ordinaryAngles.q t =
      PPT.Inertia.add (PPT.Inertia.smul (ordinaryAngles.q t) (H.A t))
        (PPT.Inertia.smul (ordinaryAngles.c t) (H.B t)) := by
    have he : H.A t = PPT.Inertia.similar H.V H.W (H.r t) := H.common t
    rw [H.similar_b,he,PPT.Inertia.similar_linear]
    unfold BalancedInput.turn BalancedInput.rotatedValue
    congr 1
    funext i
    ring
  let R : Matrix (Fin d) (Fin d) ℂ := H.A t
  let B : Matrix (Fin d) (Fin d) ℂ := H.B t
  have hb : B = P.Y 0 * R := mul_fin _ _
  calc
    _ = sinAngle t • R + cosAngle t • B := h
    _ = _ := by
      change sinAngle t • R + cosAngle t • B = (sinAngle t • 1 + cosAngle t • P.Y 0) * R
      rw [hb, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

theorem NormalizedPencil.eigen_re_ne_zero (P : NormalizedPencil d) (hd : 6 ≤ d) (i : Fin d) :
    (P.z i).re ≠ 0 := by
  have h := (P.balanced hd).sides hd i
  split at h
  · exact h.ne'
  · exact h.ne

theorem NormalizedPencil.alpha_pos (P : NormalizedPencil d) (hd : 6 ≤ d) :
    0 < (P.balanced hd).α :=
  (PPT.Inertia.leading_scalars complexCoordinates complex_eigenvalue_exists P.a P.Y P.ppt P.disk hd
    P.maxWeight P.weight_one P.phase P.real).2.2.2.1

theorem NormalizedPencil.defect_lt_one (P : NormalizedPencil d) (hd : 6 ≤ d) :
    PPT.Inertia.defect complexCoordinates (P.Y 0) < 1 := sub_pos.mp (P.alpha_pos hd)

end
end PPT.Concrete



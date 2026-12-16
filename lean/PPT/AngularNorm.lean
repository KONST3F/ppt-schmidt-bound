import PPT.AngularInput

/-!
# Triangle inequality for squared angular norms

An elementary two-vector polarization proves Cauchy's inequality for
the real cross term. No embedding from real scalars into complex scalars,
definiteness, or completeness of a function space is assumed.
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

variable {E : Average Θ K}

open PPT.Finite.Roots (root)

namespace TestMean

def mass (E : Average Θ K) (f : Θ → K) := E.eval (fun t => sq (f t))

def cross (E : Average Θ K) (f g : Θ → K) :=
  E.eval (fun t => f t*bar (g t)+g t*bar (f t))

theorem cross_comm (f g : Θ → K) : cross E g f = cross E f g := by
  apply congrArg E.eval
  funext t
  grind

theorem cross_real (M : TestMean E) {f g : Θ → K} (hf : M.regular f) (hg : M.regular g) :
    bar (cross E f g) = cross E f g := by
  have hc := M.add (M.mul hf (M.conj hg)) (M.mul hg (M.conj hf))
  unfold cross
  rw [← M.star hc]
  apply congrArg E.eval
  funext t
  simp only [Hermitian.bar_add,Hermitian.bar_mul,Hermitian.bar_bar]
  grind

theorem mass_add (f g : Θ → K) :
    mass E (fun t => f t+g t) = mass E f + mass E g + cross E f g := by
  unfold mass cross
  rw [← E.add,← E.add]
  apply congrArg E.eval
  funext t
  simp only [sq,Hermitian.bar_add]
  grind

theorem polarized (f g : Θ → K) (u v : K) (hu : bar u = u) (hv : bar v = v) :
    mass E (fun t => u*f t - v*g t) =
       (u*u)*mass E f + (v*v)*mass E g - (u*v)*cross E f g := by
  unfold mass cross
  rw [← E.scale,← E.scale,← E.scale,← E.add,← avg_sub]
  apply congrArg E.eval
  funext t
  simp only [sq,bar_sub,Hermitian.bar_mul,hu,hv]
  grind

theorem quadratic (M : TestMean E) (L : Readout K R) {f g : Θ → K}
    (hf : M.regular f) (hg : M.regular g) (u v : K) (hu : bar u = u) (hv : bar v = v) :
    0 ≤ (L.re u)^2*L.re (mass E f) + (L.re v)^2*L.re (mass E g) -
          L.re u*L.re v*L.re (cross E f g) := by
  have hp : 0 ≤ L.re (mass E (fun t => u*f t-v*g t)) :=
    L.pos _ (M.positive (M.sub (M.mul (M.regular_const u) hf) (M.mul (M.regular_const v) hg))).cone
  have h (x y : K) (hx : bar x = x) (hy : bar y = y) : bar (x*y) = x*y := by
    rw [Hermitian.bar_mul,hx,hy]
  rw [polarized f g u v hu hv,L.sub,L.add,
    L.real_mul _ _ (h u u hu hu),L.real_mul _ _ (h v v hv hv),
    L.real_mul _ _ (h u v hu hv),L.real_mul _ _ hu,L.real_mul _ _ hv,L.real_mul _ _ hu] at hp
  grind

theorem cross_factor (M : TestMean E) (L : Readout K R) {f g : Θ → K}
    (hf : M.regular f) (hg : M.regular g) :
    0 ≤ L.re (mass E f) * (4*L.re (mass E f)*L.re (mass E g) - (L.re (cross E f g))^2) := by
  have he := (M.positive hf).real
  change bar (mass E f) = mass E f at he
  have ht := M.quadratic L hf hg (cross E f g) (mass E f+mass E f)
    (M.cross_real hf hg) (by rw [Hermitian.bar_add,he])
  rw [L.add] at ht
  grind

theorem cross_bound (M : TestMean E) (L : Readout K R) {f g : Θ → K}
    (hf : M.regular f) (hg : M.regular g) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a^2 = L.re (mass E f)) (hb' : b^2 = L.re (mass E g)) :
    L.re (cross E f g) ≤ 2*a*b := by
  have h₁ := M.cross_factor L hf hg
  have h₂ := M.cross_factor L hg hf
  rw [cross_comm f g] at h₂
  rw [← ha',← hb'] at h₁ h₂
  by_cases hp : 0 < a^2+b^2
  · apply PPT.Finite.of_sq (show 0 ≤ 2*a*b by have := mul_nonneg ha hb; grind)
    apply PPT.Analytic.cancel_pos hp
    grind
  have hx := M.quadratic L hf hg 1 1 Hermitian.bar_one Hermitian.bar_one
  rw [L.one,← ha',← hb'] at hx
  have := mul_nonneg ha hb
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass_nn (M : TestMean E) (L : Readout K R) {f : Θ → K} (hf : M.regular f) :
    0 ≤ L.re (mass E f) := L.pos _ (M.positive hf).cone

variable [PPT.Finite.Roots R]

def rms (L : Readout K R) (E : Average Θ K) (f : Θ → K) :=
  root (L.re (mass E f))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem rms_sq (M : TestMean E) (L : Readout K R) {f : Θ → K} (hf : M.regular f) :
    (rms L E f)^2 = L.re (mass E f) :=
  PPT.Finite.Roots.sq _ (M.mass_nn L hf)

theorem triangle (M : TestMean E) (L : Readout K R) {f g : Θ → K}
    (hf : M.regular f) (hg : M.regular g) :
    rms L E (fun t => f t+g t) ≤ rms L E f + rms L E g := by
  have ha : 0 ≤ rms L E f := PPT.Finite.Roots.nn _
  have hb : 0 ≤ rms L E g := PPT.Finite.Roots.nn _
  have hx := M.cross_bound L hf hg ha hb (M.rms_sq L hf) (M.rms_sq L hg)
  apply PPT.Finite.of_sq (by grind)
  rw [M.rms_sq L (M.add hf hg),mass_add,L.add,L.add,← M.rms_sq L hf,← M.rms_sq L hg]
  grind

theorem rms_total (M : TestMean E) (L : Readout K R) (s : List I) (f : Θ → I → K)
    (hf : ∀ i, M.regular (fun t => f t i)) :
    L.re (E.eval (fun t => sq (total s (f t)))) ≤
      (PPT.Analytic.total s (fun i => rms L E (fun t => f t i)))^2 := by
  rw [← show (rms L E (fun t => total s (f t)))^2 = L.re (E.eval (fun t => sq (total s (f t))))
      from M.rms_sq L (M.sum s f hf)]
  apply PPT.Finite.le_sq (PPT.Finite.Roots.nn _)
  induction s with
  | nil =>
    have hh := M.rms_sq L (M.regular_const 0)
    simp only [mass,sq_zero,E.zero,L.zero] at hh
    change rms L E (fun _ => 0) ≤ 0
    exact PPT.Finite.of_sq (by grind) (by grind)
  | cons i s ih =>
    rw [PPT.Analytic.total_cons]
    apply le_trans (M.triangle L (hf i) (M.sum s f hf))
    unfold rms at ih ⊢
    grind

end TestMean
end
end PPT.Inertia

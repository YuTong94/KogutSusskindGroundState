import KSVacuum.FormTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Localization of a kinetic form by a squared partition of unity

The cutoff pair is (cos θ, sin θ). In an orthonormal frame, g is the
scaled derivative of the state and b is the state times the scaled
derivative of θ. Complex values use the underlying real inner product.
-/

noncomputable section
open Real MeasureTheory
namespace KSVacuum.Well

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rotation_energy (θ : ℝ) (g b : E) :
    ‖cos θ • g - sin θ • b‖^2 + ‖sin θ • g + cos θ • b‖^2 = ‖g‖^2 + ‖b‖^2 := by
  rw [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith [congrArg (fun r : ℝ => r * (‖g‖^2 + ‖b‖^2)) (sin_sq_add_cos_sq θ)]

def HasIntegralReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) :=
  Integrable f μ ∧ (∫ z, f z ∂μ) = a

namespace HasIntegralReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}

theorem add (h : HasIntegralReal μ f a) (k : HasIntegralReal μ g b) :
    HasIntegralReal μ (fun z => f z + g z) (a+b) :=
  ⟨h.1.add k.1,(integral_add h.1 k.1).trans (congrArg₂ (·+·) h.2 k.2)⟩

theorem mul (c : ℝ) (h : HasIntegralReal μ f a) :
    HasIntegralReal μ (fun z => c*f z) (c*a) :=
  ⟨h.1.const_mul c,(integral_const_mul c f).trans (congrArg (c*·) h.2)⟩

theorem mono (h : HasIntegralReal μ f a) (k : HasIntegralReal μ g b)
    (e : ∀ z, f z ≤ g z) : a ≤ b :=
  h.2.symm.le.trans ((integral_mono h.1 k.1 e).trans k.2.le)

theorem eq (h : HasIntegralReal μ f a) (k : HasIntegralReal μ g b)
    (e : ∀ z, f z = g z) : a = b :=
  le_antisymm (h.mono k (fun z => (e z).le)) (k.mono h (fun z => (e z).ge))

end HasIntegralReal

structure IMS (ε Z Z₁ Z₂ Q Q₁ Q₂ : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  E : Type
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  θ : Ω → ℝ
  n : Ω → ℝ
  V : Ω → ℝ
  g : Ω → E
  b : Ω → E
  slope : ∀ z, ‖b z‖^2 ≤ 2*ε*n z
  norm : HasIntegralReal μ n Z
  norm₁ : HasIntegralReal μ (fun z => cos (θ z)^2 * n z) Z₁
  norm₂ : HasIntegralReal μ (fun z => sin (θ z)^2 * n z) Z₂
  energy : HasIntegralReal μ (fun z => ‖g z‖^2/2 + V z * n z) Q
  energy₁ : HasIntegralReal μ (fun z =>
    ‖cos (θ z) • g z - sin (θ z) • b z‖^2/2 + V z * (cos (θ z)^2 * n z)) Q₁
  energy₂ : HasIntegralReal μ (fun z =>
    ‖sin (θ z) • g z + cos (θ z) • b z‖^2/2 + V z * (sin (θ z)^2 * n z)) Q₂

namespace IMS

theorem localize {ε Z Z₁ Z₂ Q Q₁ Q₂ : ℝ} (h : IMS ε Z Z₁ Z₂ Q Q₁ Q₂) :
    Z₁ + Z₂ = Z ∧ Q₁ + Q₂ ≤ Q + ε*Z := by
  let := h.meas
  let := h.group
  let := h.inner
  constructor
  · exact (h.norm₁.add h.norm₂).eq h.norm (fun z => by
      rw [← add_mul,cos_sq_add_sin_sq,one_mul])
  · refine (h.energy₁.add h.energy₂).mono (h.energy.add (h.norm.mul ε)) ?_
    intro z
    linarith only [h.slope z,rotation_energy (h.θ z) (h.g z) (h.b z),
      congrArg (fun r : ℝ => r * (h.V z * h.n z)) (sin_sq_add_cos_sq (h.θ z))]

end IMS
end KSVacuum.Well

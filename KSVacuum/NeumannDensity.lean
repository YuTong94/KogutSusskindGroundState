import KSVacuum.NeumannMarginal
import KSVacuum.NeumannTruncate

/-!
# Positive normalized pin densities and their pushforward measures
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

namespace Box
variable [Fintype I] (B : Box I) (U : Fn I)

def Z := B.J (boltz U)

omit [DecidablePred p] in
theorem Z_pos : 0 < B.Z U := B.partition U

omit [DecidablePred p] in
theorem Z_W : B.Z U = B.W U 1 := by rw [W_apply, mul_one, Z]

def marginalDensity : Fn (Pins p) := (B.Z U)⁻¹ • B.partialIntegral p (boltz U)

theorem marginal_value (x : Pins p → ℝ) :
    B.marginalDensity p U x = (B.rest p).Z (sectionFree p x U) / B.Z U := by
  rw [marginalDensity, smul_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem marginal_pos (x : Pins p → ℝ) : 0 < B.marginalDensity p U x := by
  rw [marginal_value]
  exact div_pos (Z_pos ..) (Z_pos ..)

theorem marginal_one : (B.part p).J (B.marginalDensity p U) = 1 := by
  rw [marginalDensity, map_smul, smul_eq_mul, ← B.fubini p]
  exact inv_mul_cancel₀ (B.Z_pos U).ne'

omit [DecidablePred p] in
theorem law_apply {S : Set (I → ℝ)} (hs : MeasurableSet S) :
    B.law U S = ENNReal.ofReal ((∫ z in S, boltz U z ∂B.μ) / B.Z U) := by
  rw [law, tilted_apply_eq_ofReal_integral' _ hs, integral_div]
  rfl

theorem marginal_apply {S : Set (Pins p → ℝ)} (hs : MeasurableSet S) :
    B.law U (project p ⁻¹' S) = ENNReal.ofReal (∫ x in S, B.marginalDensity p U x ∂(B.part p).μ) := by
  rw [B.law_apply U ((project_measurable p) hs), B.project_integral p _ S]
  simp only [marginalDensity, smul_apply, smul_eq_mul, integral_const_mul, div_eq_inv_mul]

theorem marginal_law : (B.law U).map (project p) = (B.part p).μ.withDensity
    (fun x => ENNReal.ofReal (B.marginalDensity p U x)) := by
  ext S hs
  rw [Measure.map_apply (project_measurable p) hs, B.marginal_apply p U hs,
    withDensity_apply _ hs]
  exact ofReal_integral_eq_lintegral_ofReal ((B.part p).integrable _).integrableOn
    (ae_of_all _ fun x => (B.marginal_pos p U x).le)

end Box

end KSVacuum.Neumann

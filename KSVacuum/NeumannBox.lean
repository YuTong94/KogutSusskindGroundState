import KSVacuum.NeumannCalculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# An integral on continuous test functions over a finite rectangular box
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [Fintype I]

namespace Box
variable (B : Box I)

abbrev μ := (volume : Measure (I → ℝ)).restrict B.carrier
abbrev marginal (i : I) := (volume : Measure ℝ).restrict (Icc (B.lo i) (B.hi i))

theorem product : B.μ = Measure.pi B.marginal := by
  rw [μ, carrier, volume_pi, ← pi_univ_Icc, Measure.restrict_pi_pi]

theorem integrable (f : Fn I) : Integrable f B.μ :=
  f.continuous.continuousOn.integrableOn_compact isCompact_Icc

def J : Fn I →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂B.μ
  map_add' f g := integral_add (B.integrable f) (B.integrable g)
  map_smul' a f := integral_const_mul a f

theorem J_apply (f : Fn I) : B.J f = ∫ x, f x ∂B.μ := rfl

theorem mono {f g : Fn I} (h : ∀ x ∈ B.carrier, f x ≤ g x) : B.J f ≤ B.J g :=
  integral_mono_ae (B.integrable _) (B.integrable _)
    ((ae_restrict_mem measurableSet_Icc).mono h)

theorem mass_pos : 0 < B.J 1 := by
  change 0 < ∫ _ in Icc B.lo B.hi, (1 : ℝ)
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc_pi,
    ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ => by
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (B.lt i).le)]
    exact sub_pos.mpr (B.lt i)

/-- Unnormalized Gibbs expectation. -/
def W (U : Fn I) : Fn I →ₗ[ℝ] ℝ where
  toFun f := B.J (boltz U * f)
  map_add' f g := by rw [mul_add, map_add]
  map_smul' a f := by rw [mul_smul_comm, map_smul]; rfl

theorem W_apply (U f : Fn I) : B.W U f = B.J (boltz U * f) := rfl

theorem wmono (U : Fn I) {f g : Fn I} (h : ∀ x ∈ B.carrier, f x ≤ g x) :
    B.W U f ≤ B.W U g :=
  B.mono fun x hx => mul_le_mul_of_nonneg_left (h x hx) (exp_pos _).le

theorem wsq (U f : Fn I) : 0 ≤ B.W U (f^2) := by
  rw [← map_zero (B.W U)]
  exact B.wmono U fun _ _ => sq_nonneg _

theorem sq (f : Fn I) : 0 ≤ B.J (f^2) := by
  rw [← map_zero B.J]
  exact B.mono fun _ _ => sq_nonneg _

end Box

end KSVacuum.Neumann

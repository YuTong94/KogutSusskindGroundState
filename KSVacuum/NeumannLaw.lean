import KSVacuum.NeumannTemperature
import KSVacuum.TiltDerivative

/-!
# The normalized box integral as a probability law
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

namespace Box
variable [Fintype I] (B : Box I) (U : Fn I)

def law := B.μ.tilted (fun x => -U x)

theorem volume_ne : NeZero B.μ := by
  refine ⟨fun e => ?_⟩
  have q := B.mass_pos
  rw [J_apply, e, integral_zero_measure] at q
  exact lt_irrefl _ q

theorem exp_integrable : Integrable (fun x => exp (-U x)) B.μ := B.integrable (boltz U)

instance probability : IsProbabilityMeasure (B.law U) := by
  let := B.volume_ne
  exact isProbabilityMeasure_tilted (B.exp_integrable U)

theorem mem : ∀ᵐ x ∂B.law U, x ∈ B.carrier :=
  (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

theorem lp (f : Fn I) : MemLp f 2 (B.law U) := by
  obtain ⟨C, _, h⟩ := B.bounded f
  apply MemLp.of_bound f.continuous.aestronglyMeasurable C
  filter_upwards [B.mem U] with x hx
  exact h x hx

theorem integrable_law (f : Fn I) : Integrable f (B.law U) :=
  (B.lp U f).integrable (by norm_num)

theorem mean (f : Fn I) : (∫ x, f x ∂B.law U) = B.avg U f := by
  rw [law, integral_tilted, avg_apply, W_apply, W_apply, mul_one, J_apply, J_apply,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, mul_apply, boltz_apply]
  ring

theorem variance_eq (f : Fn I) : ProbabilityTheory.variance f (B.law U) =
    B.avg U (f^2) - (B.avg U f)^2 := by
  rw [ProbabilityTheory.variance_eq_sub (B.lp U f), ← B.mean U f, ← B.mean U (f^2)]
  rfl

theorem covariance_eq (f g : Fn I) : ProbabilityTheory.covariance f g (B.law U) =
    B.avg U (f*g) - B.avg U f * B.avg U g := by
  rw [ProbabilityTheory.covariance_eq_sub (B.lp U f) (B.lp U g), ← B.mean U f,
    ← B.mean U g, ← B.mean U (f*g)]
  rfl

theorem tilt (f : Fn I) (t : ℝ) :
    (B.law U).tilted (fun x => t * f x) = B.law (U - t • f) := by
  unfold law
  rw [tilted_tilted (B.exp_integrable U)]
  congr 1
  ext x
  simp
  ring

theorem avg_mono {f g : Fn I} (h : ∀ x ∈ B.carrier, f x ≤ g x) :
    B.avg U f ≤ B.avg U g := by
  rw [avg_apply, avg_apply]
  exact div_le_div_of_nonneg_right (B.wmono U h) (B.partition_pos _).le

theorem avg_le {f : Fn I} {C : ℝ} (h : ∀ x ∈ B.carrier, f x ≤ C) :
    B.avg U f ≤ C := by
  simpa [avg_one] using B.avg_mono U (f := f) (g := C • 1) (by simpa using h)

end Box

end KSVacuum.Neumann

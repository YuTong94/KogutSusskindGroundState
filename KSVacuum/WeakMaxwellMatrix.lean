import KSVacuum.WeakMaxwellInfima
import KSVacuum.PhysicalUniformMatrix

/-!
# The two spectral bounds with fundamental matrix traces and explicit smoothed periods
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox

open UniformGap UniformGap.MatrixModel
variable {m N : ℕ} [NeZero N] (hm : 1 < m)

/-- The periods are taken after all reductions on the specified plan.
The smoothed averages can lie in the closed unit ball. -/
def periods (U : Config N) (i : Axis) :=
  (Plan.manuscript m hm N).2.period Smoothing.profile (field (NeZero.pos N) U) i

theorem pin_periods (U : Config N) :
    pin (NeZero.pos N) hm U = 2 * (‖periods hm U .x - 1‖^2 + ‖periods hm U .y - 1‖^2) :=
  rfl

/-- One plaquette per site, with the real part of the fundamental trace,
and the two winding products of the specified C⁴ smoothing. -/
def matrixFamily (N : ℕ) [NeZero N] (x u : ℝ) (z : Domain N) :=
  x/2 * casimir z +
  2*(N:ℝ)^2/x * (∫ U : Config N,
    (∑ p : Sites N, (2 - (loopMatrix U p).trace.re)) * ‖z.val U‖^2 ∂law N) +
  u/x * ∫ U : Config N,
    (2 * (‖periods hm U .x - 1‖^2 + ‖periods hm U .y - 1‖^2)) * ‖z.val U‖^2 ∂law N

theorem family_matrix (N : ℕ) [NeZero N] (x u : ℝ) :
    family hm N x u = matrixFamily hm N x u := by
  funext z
  unfold family expectation matrixFamily
  simp_rw [plaquettes_eq,pin_periods]

variable {hm}

theorem matrix_path (q : CommonGap hm) (X : ℝ) (hX : 0 < X) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      (∀ x ∈ Set.Ioc (0:ℝ) X, γ ≤ Variational.gap (matrixFamily hm N x 1)) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, γ ≤ Variational.gap (matrixFamily hm N X u)) := by
  obtain ⟨γ,h,b⟩ := q X hX
  refine ⟨γ,h,fun N _ f e => ?_⟩
  simp only [← family_matrix]
  exact b N f e

end KSVacuum.Physical.FixedBox

import KSVacuum.WeakMaxwellMatrixLaws

/-!
# The pinned spectral gap in SU(2) matrix coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate
open UniformGap
variable {N m : ℕ} [NeZero N] (hm : 1 < m)

def readExpectation (W : ConfigSU N → ℝ) (z : Domain N) :=
  ∫ V, W V * ‖z.val ((configurations N).symm V)‖^2 ∂matrixLaw N

theorem read_expectation (W : ConfigSU N → ℝ) (z : Domain N) :
    readExpectation W z = expectation (W ∘ toSU) z.val := by
  rw [readExpectation,← (configurations_law N).integral_comp',expectation]
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

/-- Matrix formula for the family. The electric term is in inverse
side-length units. Magnetic and pin integrals use product Haar probability
on the SU(2) matrices. -/
def hamiltonian (N : ℕ) [NeZero N] (x u : ℝ) (z : Domain N) :=
  x/2 * casimir z + 2*(N:ℝ)^2/x * readExpectation magneticSum z +
    u/x * readExpectation (pinMatrix hm) z

theorem hamiltonian_eq (N : ℕ) [NeZero N] (x u : ℝ) :
    hamiltonian hm N x u = family hm N x u := by
  funext z
  rw [hamiltonian,family,read_expectation,read_expectation,
    show magneticSum ∘ toSU = plaquettes N from funext magnetic_toSU,
    show pinMatrix hm ∘ toSU = pin (NeZero.pos N) hm from funext (pin_toSU hm)]

theorem hamiltonian_gap (N : ℕ) [NeZero N] (x u : ℝ) :
    Variational.gap (hamiltonian hm N x u) = gap (NeZero.pos N) hm x u := by
  rw [hamiltonian_eq,family_eq]
  rfl

variable {hm}

theorem hamiltonian_path (q : CommonGap hm) (X : ℝ) (hX : 0 < X) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      (∀ x ∈ Set.Ioc (0:ℝ) X, γ ≤ Variational.gap (hamiltonian hm N x 1)) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, γ ≤ Variational.gap (hamiltonian hm N X u)) := by
  obtain ⟨γ,h,b⟩ := q X hX
  refine ⟨γ,h,fun N _ f e => ?_⟩
  simp only [hamiltonian_eq]
  exact b N f e

end KSVacuum.Physical.FixedBox.Fundamental

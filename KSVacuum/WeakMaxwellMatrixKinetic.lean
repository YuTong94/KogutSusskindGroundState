import KSVacuum.WeakMaxwellMatrixDomain

/-!
# Strong SU(2) angular derivatives and the transported electric energy
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate InnerProductSpace
variable {N m : ℕ}
open UniformGap

variable [NeZero N]

/-- Sum over both spatial directions, all lattice sites, and all three
axes of the left SU(2) action on each link. -/
def kinetic (z : MatrixState N) :=
  ∑ i, ‖deriv (matrixOrbit i z.val) 0‖^2

theorem derivative (v : Domain N) (i : Generator N) :
    HasDerivAt (matrixOrbit i (physicalEquiv N v).val)
      (coordinates N (partialD (NeZero.pos N) .physical i v)) 0 := by
  rw [physicalEquiv_apply,orbit_eq]
  exact (realCoordinates N).hasFDerivAt.comp_hasDerivAt 0
    (Physical.smooth v i).hasDerivAt

theorem kinetic_eq (v : Domain N) : kinetic (physicalEquiv N v) = casimir v := by
  unfold kinetic casimir
  refine sum_congr rfl fun i _ => ?_
  rw [(derivative v i).deriv,LinearIsometryEquiv.norm_map]

def matrixExpectation (W : ConfigSU N → ℝ) (z : MatrixState N) :=
  ∫ V, W V * ‖z.val V‖ ^ 2 ∂matrixLaw N

theorem matrixExpectation_eq (W : ConfigSU N → ℝ) (v : Domain N) :
    matrixExpectation W (physicalEquiv N v) = readExpectation W v := by
  apply integral_congr_ae
  filter_upwards [physicalEquiv_ae v] with V h
  rw [h,Function.comp_apply]

variable (hm : 1 < m)

/-- The pinned Hamiltonian as a quadratic form in matrix variables. -/
def matrixEnergy (N : ℕ) [NeZero N] (x u : ℝ) (z : MatrixState N) :=
  x/2 * kinetic z + 2*(N:ℝ)^2/x * matrixExpectation magneticSum z +
    u/x * matrixExpectation (pinMatrix hm) z

theorem matrixEnergy_eq (x u : ℝ) (v : Domain N) :
    matrixEnergy hm N x u (physicalEquiv N v) = family hm N x u v := by
  rw [matrixEnergy,kinetic_eq,matrixExpectation_eq,matrixExpectation_eq,
    ← hamiltonian_eq,hamiltonian]

end KSVacuum.Physical.FixedBox.Fundamental

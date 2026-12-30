import KSVacuum.WeakMaxwellMatrixSpectrum
import KSVacuum.PhysicalPinnedGap

/-!
# The two fixed-box lower bounds for the gauge-invariant SU(2) matrix Hamiltonian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate InnerProductSpace
variable {N m : ℕ}

def matrixDifference (hm : 1 < m) (n : Size N) (x u : ℝ) :=
  have : NeZero N := ⟨n.pos.ne'⟩
  Variational.gap (matrixEnergy hm N x u)

theorem matrixDifference_eq (hm : 1 < m) (n : Size N) (x u : ℝ) :
    matrixDifference hm n x u = gap n.pos hm x u := by
  have : NeZero N := ⟨n.pos.ne'⟩
  exact matrix_gap (N := N) hm x u

def matrixPinned (hm : 1 < m) (X : ℝ) : Set ℝ :=
  {z | ∃ (N : ℕ) (n : Size N) (x : ℝ), 0 < x ∧ x ≤ X ∧ matrixDifference hm n x 1 = z}

def matrixUnpinning (hm : 1 < m) (X : ℝ) : Set ℝ :=
  {z | ∃ (N : ℕ) (n : Size N) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ matrixDifference hm n X u = z}

/-- Both positive infima, using the strong electric derivatives and matrix
trace terms on the gauge-invariant part of the product Haar space. -/
theorem matrix_theorem_one_infima :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ hm : 1 < 2^j, 36 ≤ 2^j ∧
      ∀ X : ℝ, 0 < X → 0 < sInf (matrixPinned hm X) ∧
        0 < sInf (matrixUnpinning hm X) := by
  simp only [matrixPinned,matrixUnpinning,matrixDifference_eq]
  exact theorem_one_infima

/-- The same positive constant works on both segments, uniformly in the
lattice size. The dyadic ratio is chosen independently of the final X. -/
theorem matrix_theorem_one :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ hm : 1 < 2^j, 36 ≤ 2^j ∧
      ∀ X : ℝ, 0 < X → ∃ γ : ℝ, 0 < γ ∧
        ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
          (∀ x ∈ Set.Ioc (0:ℝ) X, γ ≤ Variational.gap (matrixEnergy hm N x 1)) ∧
          (∀ u ∈ Set.Icc (0:ℝ) 1, γ ≤ Variational.gap (matrixEnergy hm N X u)) := by
  simp only [Variational.gap,matrix_first,matrix_second]
  exact theorem_one

end KSVacuum.Physical.FixedBox.Fundamental

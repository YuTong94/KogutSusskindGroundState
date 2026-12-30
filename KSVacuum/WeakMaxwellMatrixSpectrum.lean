import KSVacuum.WeakMaxwellMatrixLevels

/-!
# The SU(2) matrix Hamiltonian has the same complete ordered spectrum
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate InnerProductSpace
variable {N m : ℕ}

variable [NeZero N] (hm : 1 < m) {x X u : ℝ}

/-- One spectral sequence diagonalizes both quadratic forms. In particular,
the first excited level in either model counts multiplicity. -/
theorem matrix_spectrum (n : Size N) (hx : 0 < x) (hu : 0 ≤ u) :
    ∃ S : HeatSpectrum,
      Nonempty (SpectralForm (UniformGap.Domain N) (family hm N x u) S.level) ∧
      Nonempty (SpectralForm (MatrixState N) (matrixEnergy hm N x u) S.level) ∧
      Variational.first (matrixEnergy hm N x u) = S.level 0 ∧
      Variational.second (matrixEnergy hm N x u) = S.level 1 ∧
      Variational.gap (matrixEnergy hm N x u) = S.gap := by
  obtain ⟨S,⟨d⟩,_⟩ := spectrum hm n hx hu
  let D := transportSpectrum (physicalEquiv N) (matrixEnergy_eq hm x u) d
  exact ⟨S,⟨d⟩,⟨D⟩,Variational.spectrum D⟩

theorem target_gap (n : Size N) (hX : 0 < X) :
    Variational.gap (matrixEnergy hm N X 0) =
      X * (UniformGap.E₁ N X - UniformGap.E₀ N X) := by
  rw [Variational.gap,matrix_second,matrix_first,target_difference hm n hX]

end KSVacuum.Physical.FixedBox.Fundamental

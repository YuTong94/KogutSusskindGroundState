import KSVacuum.WeakMaxwellMatrixFlow

/-!
# The gauge-invariant SU(2) form domain and its unitary identification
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

def realCoordinates (N : ℕ) : Hilbert N ≃L[ℝ] MatrixHilbert N where
  toLinearEquiv := (coordinates N).toLinearEquiv.restrictScalars ℝ
  continuous_toFun := (coordinates N).continuous
  continuous_invFun := (coordinates N).symm.continuous

theorem orbit_differentiable (i : Generator N) (v : Hilbert N) :
    DifferentiableAt ℝ (matrixOrbit i (coordinates N v)) 0 ↔
      DifferentiableAt ℝ (orbit (NeZero.pos N) i v) 0 := by
  rw [orbit_eq]
  exact (realCoordinates N).comp_differentiableAt_iff (f := orbit (NeZero.pos N) i v) (x := 0)

theorem gauge_fixed (v : Hilbert N) :
    (∀ g, pullGauge g (coordinates N v) = coordinates N v) ↔
      ∀ g, pull (NeZero.pos N) g v = v := by
  constructor
  · intro p g
    apply (coordinates N).injective
    rw [coordinates_pull,p]
  · intro p g
    obtain ⟨f,rfl⟩ := (gauges N).surjective g
    rw [← coordinates_pull,p]

def matrixDomain (N : ℕ) [NeZero N] : Submodule ℂ (MatrixHilbert N) :=
  (domain (NeZero.pos N) .physical).map (coordinates N : Hilbert N →ₗ[ℂ] MatrixHilbert N)

/-- The matrix form domain consists precisely of the gauge-fixed vectors
with all strong first derivatives along individual left translations. -/
theorem mem_matrixDomain (v : MatrixHilbert N) :
    v ∈ matrixDomain N ↔ (∀ i, DifferentiableAt ℝ (matrixOrbit i v) 0) ∧
      ∀ g, pullGauge g v = v := by
  obtain ⟨w,rfl⟩ := (coordinates N).surjective v
  simp only [orbit_differentiable,gauge_fixed]
  change (∃ y ∈ domain (NeZero.pos N) .physical, coordinates N y = coordinates N w) ↔
    w ∈ domain (NeZero.pos N) .physical
  exact ⟨fun ⟨y,h,e⟩ => (coordinates N).injective e ▸ h,fun h => ⟨w,h,rfl⟩⟩

abbrev MatrixState (N : ℕ) [NeZero N] := ↥(matrixDomain N)

def physicalEquiv (N : ℕ) [NeZero N] : Domain N ≃ₗᵢ[ℂ] MatrixState N :=
  (coordinates N).submoduleMap (domain (NeZero.pos N) .physical)

theorem physicalEquiv_apply (v : Domain N) :
    (physicalEquiv N v).val = coordinates N v.val := rfl

theorem physicalEquiv_ae (v : Domain N) :
    ((physicalEquiv N v).val : ConfigSU N → ℂ) =ᵐ[matrixLaw N]
      v.val ∘ (configurations N).symm :=
  coordinates_ae v.val

end KSVacuum.Physical.FixedBox.Fundamental

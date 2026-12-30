import KSVacuum.WeakMaxwellMatrixDomain
import KSVacuum.PhysicalUniformComplete

/-!
# The full gauge-fixed SU(2) Hilbert space and density of the electric form domain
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

def matrixInvariant (N : ℕ) [NeZero N] : Submodule ℂ (MatrixHilbert N) :=
  (invariant (NeZero.pos N)).map (coordinates N : Hilbert N →ₗ[ℂ] MatrixHilbert N)

theorem mem_matrixInvariant (v : MatrixHilbert N) :
    v ∈ matrixInvariant N ↔ ∀ g, pullGauge g v = v := by
  obtain ⟨z,rfl⟩ := (coordinates N).surjective v
  rw [gauge_fixed]
  change (∃ y ∈ invariant (NeZero.pos N), coordinates N y = coordinates N z) ↔
    z ∈ invariant (NeZero.pos N)
  exact ⟨fun ⟨y,h,e⟩ => (coordinates N).injective e ▸ h,fun h => ⟨z,h,rfl⟩⟩

theorem matrixInvariant_closed (N : ℕ) [NeZero N] :
    IsClosed (matrixInvariant N : Set (MatrixHilbert N)) := by
  have e : (matrixInvariant N : Set (MatrixHilbert N)) =
      {v : MatrixHilbert N | ∀ g, pullGauge g v = v} :=
    Set.ext mem_matrixInvariant
  rw [e,Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_eq (pullGauge g).continuous continuous_id

abbrev MatrixSpace (N : ℕ) [NeZero N] := ↥(matrixInvariant N)

/-- Product Haar L² isometry restricted to the two entire invariant sectors. -/
def gaugeEquiv (N : ℕ) [NeZero N] : Space N ≃ₗᵢ[ℂ] MatrixSpace N :=
  (coordinates N).submoduleMap (invariant (NeZero.pos N))

def embedMatrix (v : MatrixState N) : MatrixSpace N :=
  ⟨v.val,(mem_matrixInvariant _).mpr ((mem_matrixDomain _).mp v.property).2⟩

theorem embedMatrix_eq (v : Domain N) :
    embedMatrix (physicalEquiv N v) = gaugeEquiv N (includeState v) := rfl

/-- Every invariant L² vector is a norm limit of gauge-invariant vectors
with finite electric energy. -/
theorem matrix_dense (v : MatrixSpace N) : ∃ u : ℕ → MatrixState N,
    Tendsto (fun i => embedMatrix (u i)) atTop (𝓝 v) := by
  obtain ⟨z,rfl⟩ := (gaugeEquiv N).surjective v
  obtain ⟨u,h⟩ := UniformGap.dense z
  exact ⟨fun i => physicalEquiv N (u i),
    ((gaugeEquiv N).continuous.tendsto z).comp h⟩

end KSVacuum.Physical.FixedBox.Fundamental

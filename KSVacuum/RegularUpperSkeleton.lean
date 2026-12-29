import KSVacuum.RegularUpperHeat
import KSVacuum.RegularUpperAverage
import KSVacuum.MicroHeatSlice

/-!
# Uniform Wilson decay for the full symmetric product and its limits
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
open scoped ENNReal
namespace MicroSlice
variable {N M T : ℕ} {a c θ : ℝ}
  (U : Edge N M T → GroupQ) (t : ZMod T) (x : SpatialSite N M) (i : Axis)

variable [NeZero N] [NeZero M]
  {K : (SpatialEdge N M → GroupQ) → (SpatialEdge N M → GroupQ) → ℝ}
  (ha : 0 < a) (hc : 0 < c) (small : 36 * (a*c) ≤ 1)
include ha hc small

theorem controlled_walk (n : ℕ) :
    Controlled (N := N) (M := M) a c (walkKernel a c spatialPotential n) := by
  have p (x : SpatialEdge N M → GroupQ) : 0 ≤ spatialPotential x :=
    (spatialPotential_range x).1
  refine controlled_of_bounds ha hc (fun P Q => ?_) (fun P Q =>
    walkKernel_time ha hc small n P Q spatialPotential_continuous p)
  exact walkKernel_slices ha hc small (exponent_spatial c) n P Q spatialPotential_continuous p
    (fun j => slice_upper ha hc small (exponent_pos hc).le (exponent_time hc) n j P Q)

/-- Any pointwise physical limit, with arbitrary rates of temporal refinement. -/
theorem controlled_limit {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → ℕ}
    (h : ∀ P Q, Tendsto (fun i => walkKernel a c spatialPotential (m i) P Q) l (𝓝 (K P Q))) :
    Controlled a c K :=
  Controlled.limit (F := fun i => walkKernel a c spatialPotential (m i))
    (Eventually.of_forall fun i => controlled_walk ha hc small (m i)) h

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh

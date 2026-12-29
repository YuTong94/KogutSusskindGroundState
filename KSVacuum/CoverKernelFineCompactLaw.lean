import KSVacuum.CoverKernelSemigroupRing

/-!
# Physical compact-period law for any exact subdivision
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

open Function (uncurry)
open Physical.PW.Micro Mesh.MicroSlice Physical.Projection

variable {N T m r k : ℕ} [NeZero N] {x c : ℝ}
  (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hc : 0 < c)
  (walk : 36*(x/N*c) ≤ 1)

include hc in
theorem micro_pos : 0 < c/N :=
  div_pos hc (Nat.cast_pos.mpr (NeZero.pos _))

def physicalHeat (U V : SpatialEdge N N → GroupQ) :=
  (fullProblem hN hm hx (le_refl 0)).density
    (micro_pos (N := N) hc) (squareConfig U) (squareConfig V)

attribute [local irreducible] Problem.density

theorem physicalHeat_measurable : Measurable (uncurry (physicalHeat hN hm hx hc)) :=
  pull_measurable ((fullProblem hN hm hx (le_refl 0)).density
    (micro_pos (N := N) hc))
      ((fullProblem hN hm hx (le_refl 0)).density_measurable (micro_pos (N := N) hc))

include walk in
theorem physicalHeat_limit :
    uncurry (physicalHeat hN hm hx hc) =ᵐ[(planeLaw N N).prod (planeLaw N N)]
      uncurry (kernelLimit (x/N) c spatialPotential) := by
  have h := (squareSpatial_law (N := N)).prod (squareSpatial_law (N := N))
  have j := spatial_continuous (N := N) (M := N) (div_pos hx (Nat.cast_pos.mpr (NeZero.pos _))) hc walk
  rw [show (planeLaw N N).prod (planeLaw N N) = _ from h.map_eq.symm]
  apply (ae_map_iff h.measurable.aemeasurable
    (measurableSet_eq_fun (physicalHeat_measurable hN hm hx hc) j.measurable)).mpr
  filter_upwards [Evolution.physical_kernel hN hm hx hc walk] with z e
  change physicalHeat hN hm hx hc (squareSpatial z.1) (squareSpatial z.2) = _
  rw [physicalHeat,squareConfig_spatial,squareConfig_spatial]
  exact e

variable [NeZero r] [NeZero T]

theorem physical_flatten (e : T = r*(k+1)) :
    MeasurePreserving (flatten N e)
      (fineLaw hN hm hx (le_refl 0) (micro_pos (N := N) hc) r k)
      ((product probability (Rect.Edge N N T)).withDensity (density (physicalHeat hN hm hx hc))) := by
  refine local_law (physicalHeat hN hm hx hc) (NeZero.pos N)
    (Projection.factor hN hm hx (le_refl 0) (micro_pos (N := N) hc)) ?_ e
  intro U V v
  rw [physicalHeat,squareConfig_spatial,squareConfig_spatial]
  rfl

include walk in
theorem physical_record (e : T = r*(k+1)) (b : 2 ≤ T) :
    MeasurePreserving (flatten N e)
      (fineLaw hN hm hx (le_refl 0) (micro_pos (N := N) hc) r k)
      ((product probability (Rect.Edge N N T)).withDensity
        (density (kernelLimit (x/N) c spatialPotential))) :=
  ⟨(flatten N e).measurable,(physical_flatten hN hm hx hc e).map_eq.trans
    (withDensity_congr_ae (density_congr_ae b (physicalHeat_limit hN hm hx hc walk)))⟩

end KSVacuum.Haar.Forest.Rect.Slices

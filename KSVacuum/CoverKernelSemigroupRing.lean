import KSVacuum.CoverKernelSemigroupIdentification
import KSVacuum.CoverKernelFineHeat
import KSVacuum.RegularUpperPair

/-!
# Exact microscopic ring law with the continuous spatial walk kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices
open TimeRing Physical Mesh Physical.PW.Micro Mesh.MicroSlice

open Function (uncurry)
variable {N T m l : ℕ} [NeZero N] [NeZero T] [NeZero l]
  {x c : ℝ} {hm : 1 < m} (d : Size N) (g : Weak.Split m hm N x)
  (hx : 0 < x) (hδ : 0 < c*g.b/x) (hc : 0 < c) (small : 36*(x/N*c) ≤ 1)

include hc small

omit [NeZero T] [NeZero l] in
theorem heat_limit :
    uncurry (heat d g hx hδ) =ᵐ[(planeLaw N N).prod (planeLaw N N)]
      uncurry (kernelLimit (x/N) c spatialPotential) := by
  have h := (squareSpatial_law (N := N)).prod (squareSpatial_law (N := N))
  have j := spatial_continuous (N := N) (M := N) (div_pos hx (Nat.cast_pos.mpr d.pos)) hc small
  rw [show (planeLaw N N).prod (planeLaw N N) = _ from h.map_eq.symm]
  apply (ae_map_iff h.measurable.aemeasurable
    (measurableSet_eq_fun (heat_measurable d g hx hδ) j.measurable)).mpr
  filter_upwards [Evolution.physical_kernel (unitBox d hm hx).hN hm hx hc small] with z e
  change heat d g hx hδ (squareSpatial z.1) (squareSpatial z.2) = _
  rw [heat,squareConfig_spatial,squareConfig_spatial]
  exact e

theorem walk_law (e : T = l*(Microscopic.inside g+1)) (b : 2 ≤ T) :
    MeasurePreserving (flatten N e) (Microscopic.measure d g hx hδ l)
      ((product probability (Rect.Edge N N T)).withDensity
        (density (kernelLimit (x/N) c spatialPotential))) :=
  ⟨(flatten N e).measurable,(heat_law d g hx hδ e).map_eq.trans
    (withDensity_congr_ae (density_congr_ae b (heat_limit d g hx hδ hc small)))⟩

end KSVacuum.Haar.Forest.Rect.Slices

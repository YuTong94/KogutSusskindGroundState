import KSVacuum.RectHessianGrid
import KSVacuum.SlabMetric

/-!
# Identifying the grid pseudometric with the lifted maximum distance
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset

omit [NeZero n] [NeZero m] [NeZero l] [NeZero M] [NeZero T] in
theorem cycle_iff (a b : ZMod N) :
    (Hessian.Grid.cycle N).dist a b ≤ r ↔ Around r a b := by
  rw [(Hessian.Grid.cycle N).sym]
  change (b-a).valMinAbs.natAbs ≤ r ↔ _
  constructor
  · exact fun h => ⟨_,h,by rw [ZMod.coe_valMinAbs,add_sub_cancel]⟩
  rintro ⟨v,e,rfl⟩
  rw [add_sub_cancel_left]
  exact (Uneven.Slab.reduction_dist v).trans e

omit [NeZero n] [NeZero m] [NeZero l] in
theorem torus_iff (x y : Vert N M T) :
    (Hessian.Grid.torus N M T).dist x y ≤ r ↔ Near r x y := by
  change max ((Hessian.Grid.cycle N).dist x.1 y.1)
    (max ((Hessian.Grid.cycle M).dist x.2.1 y.2.1)
      ((Hessian.Grid.cycle T).dist x.2.2 y.2.2)) ≤ r ↔ _
  rw [max_le_iff,max_le_iff,cycle_iff,cycle_iff,cycle_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.east,h.north,h.time⟩⟩

theorem scalar_iff (i j : P.Scalar) :
    P.scalarGrid.dist i j ≤ r ↔ Near r (P.location i) (P.location j) := torus_iff _ _

def siteDist (v : Vert n m l) (i : P.Scalar) := (Hessian.Grid.torus n m l).dist v (P.location i)

theorem triangle (i j : P.Scalar) : P.scalarGrid.dist i j ≤ P.siteDist v i + P.siteDist v j := by
  have t := (Hessian.Grid.torus n m l).triangle (P.location i) v (P.location j)
  rw [(Hessian.Grid.torus n m l).sym _ v] at t
  exact t

end KSVacuum.Haar.Forest.Rect.Mesh

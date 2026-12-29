import KSVacuum.RectBlockExponential
import KSVacuum.EllipticCoverEnergyFlowSeriesAssignment
import KSVacuum.RectTreePeriodic

/-!
# Exact periodization of the leading action on quaternion link tangents
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
variable {k n m l r N M T X Y L : ℕ}
  (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero X] [NeZero Y] [NeZero L]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy.Flow
variable {d : ℕ} {g f : AxisMap d} {c B α : ℝ} (D : Responses g f c)
  (grid : CompleteGrid g f c B α) (fam : PeriodicGrid.Family g f N M X Y c B α)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B α)
  (U : PeriodicGrid.Forms.Columns g f T N M X Y c)
  (h : X ∣ L) (q : Y ∣ L) (A : Edge N M T → ℍ)

theorem data_lifted : prescribed (data A a) = lifted A a := by
  funext z
  rw [prescribed_at,data,map_intCast]
  rfl

include grid fam hc sf r₀

theorem leading_cell :
    D.value (root x) (lifted A a) =
      U.assigned h q (data A a) (x.1,x.2.1) (-(ZMod.finEquiv T).symm x.2.2) := by
  rw [← data_lifted,D.quotient_cell grid hc fam sf r₀ U _ h q]
  simp only [lowerCorner,TreeChart.root,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← map_natCast (ZMod.finEquiv T).symm,ZMod.natCast_zmod_val]

theorem leading_quad : leading D A = quad U h q A := by
  rw [leading,quad]
  refine sum_congr rfl fun a _ => ?_
  rw [plane_order,← time_order (T := T) (fun t => ∑ y, U.assigned h q (data A a) y t)]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    leading_cell (x,y,t) a D grid fam hc sf r₀ U h q A

end KSVacuum.Haar.Forest.Rect.Linearized

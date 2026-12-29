import KSVacuum.RectHomotopyQuadratic
import KSVacuum.RectBlockSourceSite

/-!
# A parent-cell sum in the spatial regions and subdivided time coordinates
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Finset
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy.Flow Blocking
variable {k n m l N M T : ℕ}
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero k]
  (Q : Mesh k N M (l*k) n m l) (Z : Edge N M (l*k) → ℍ)
  (h : Ordinary Q.east) (d : Ordinary Q.north) (s : ∀ τ, Q.time.axis.t τ = τ*k)
  (v : Vert n m l) (t : Fin l) (a : Fin 3)

include s

omit [NeZero n] [NeZero m] [NeZero N] [NeZero M] in
theorem time_of_piece (j : ℕ) (hj : j < k) :
    Q.time.owner (ZMod.finEquiv (l*k) (Blocking.address k t j)) = ZMod.finEquiv l t := by
  apply time_owner Q s t (0,0,ZMod.finEquiv (l*k) (Blocking.address k t j)) j hj
  apply (ZMod.finEquiv (l*k)).injective
  simp only [Int.cast_natCast,map_natCast,ZMod.natCast_zmod_val]

omit [NeZero n] [NeZero m] in
theorem gather_pieces (F : Vert N M (l*k) → ℝ) :
    Q.gather F v =
      ∑ j ∈ range k, ∑ y ∈ region Q.east.axis Q.north.axis N M (v.1,v.2.1),
        F (y.1,y.2,ZMod.finEquiv (l*k) (Blocking.address k ((ZMod.finEquiv l).symm v.2.2) j)) := by
  rw [gather,Finset.sum_filter,plane_order,← (ZMod.finEquiv (l*k)).toEquiv.sum_comp,address_sum]
  trans ∑ t : Fin l, if t = (ZMod.finEquiv l).symm v.2.2 then
      ∑ j ∈ range k, ∑ y ∈ region Q.east.axis Q.north.axis N M (v.1,v.2.1),
        F (y.1,y.2,ZMod.finEquiv (l*k) (Blocking.address k t j)) else 0
  · refine sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_const_zero (s := range k) (M := ℝ),← Finset.sum_ite_irrel]
    refine sum_congr rfl fun j hj => ?_
    have a := Q.time_of_piece s t j (mem_range.mp hj)
    have b : ZMod.finEquiv l t = v.2.2 ↔ t = (ZMod.finEquiv l).symm v.2.2 :=
      (ZMod.finEquiv l).toEquiv.eq_symm_apply.symm
    simp only [region,Finset.sum_filter,Fintype.sum_prod_type,RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe,parentCell,a,Prod.ext_iff,b,PeriodicGrid.inCell]
    split_ifs with h
    · simp [h,Partition.owner]
    · simp [h]
  · simp

end KSVacuum.Haar.Forest.Rect.Mesh

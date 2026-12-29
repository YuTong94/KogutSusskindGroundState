import KSVacuum.RectHomotopyIndex
import KSVacuum.EllipticPeriodicFormIndividual
import KSVacuum.RectBlockIndependent

/-!
# The linear minimum produces the next assigned cell, color by color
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
variable {X Y L r p : ℕ} [NeZero X] [NeZero Y] [NeZero L]
  {g f : AxisMap r} {u u' : AxisMap p} {c B β : ℝ}
  (D : Responses g f c) (grid₀ : CompleteGrid g f c B β)
  (D' : Responses u u' c) (grid₁ : CompleteGrid u u' c B β)
  (child : PeriodicGrid.Family g f N M X Y c B β)
  (parent : PeriodicGrid.Family u u' n m X Y c B β)
  (east : Cascade u g Q.east.axis) (north : Cascade u' f Q.north.axis)
  (hX : X ∣ L) (hY : Y ∣ L)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B β)
  (R : Edge n m l → Color) (q₀ : LeastLift Q D R Z)
  (U : Columns g f (l*k) N M X Y c) (W : Columns u u' l n m X Y c)

omit [NeZero n] [NeZero m] in
include s grid₀ child hc sf r₀ in
theorem gathered_assignment :
    Q.gather (fun x => D.value (root x) (lifted Z a)) v =
      ∑ j ∈ range k, ∑ y ∈ region Q.east.axis Q.north.axis N M (v.1,v.2.1),
        U.assigned hX hY (data Z a) y (-Blocking.address k ((ZMod.finEquiv l).symm v.2.2) j) := by
  rw [Q.gather_pieces s v]
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  rw [leading_cell _ a D grid₀ child hc sf r₀ U hX hY Z]
  simp

include q₀ h d s grid₀ child parent east north hc sf r₀

theorem assigned_channel :
    (k:ℝ) * Q.gather (fun x => D.value (root x) (lifted Z a)) v =
      W.assigned hX hY (data (imaginary R) a) (v.1,v.2.1) (-(ZMod.finEquiv l).symm v.2.2) := by
  obtain ⟨U⟩ := exists_columns child hc (l*k)
  have q := q₀.channel Q a D grid₀ child hc sf r₀ U Z R (implements Q h d s)
  rw [Q.gathered_assignment Z s v a D grid₀ child hX hY hc sf r₀ U]
  exact (q.cell_scale east north hX hY _ _ hc W U _ parent.east.toRepeats parent.north.toRepeats
    child.east.toRepeats child.north.toRepeats Q.east.periodic Q.north.periodic _).symm

include grid₁ hX hY in
theorem assigned_quadratic :
    (k:ℝ) * Q.parentQuadratic D Z v = childQuadratic D' (imaginary R) v := by
  obtain ⟨W⟩ := exists_columns parent hc l
  unfold parentQuadratic gather childQuadratic
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [leading_cell v a D' grid₁ parent hc sf r₀ W hX hY (imaginary R)]
  exact Q.assigned_channel Z h d s v a D grid₀ child parent east north hX hY hc sf r₀ R q₀ W

end KSVacuum.Haar.Forest.Rect.Mesh

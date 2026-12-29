import KSVacuum.CoverKernelPatch
import KSVacuum.RectHessianDistance

/-!
# Lifts of actual parent cells and nearest free-link coordinates
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {n m l : ℕ} (P : Mesh k N M T n m l)


/-- Half-open parent cell assignment before reduction modulo the parent periods. -/
def parent (P : Mesh k N M T n m l) (x : Site) : Sheet :=
  (P.east.axis.cell x.1.valMinAbs,P.north.axis.cell x.2.1.valMinAbs,
    P.time.axis.cell x.2.2.valMinAbs)

theorem parent_distance {x y : Site} (h : Rect.Near r x y) :
    Sheets.lattice.dist (parent P y) (parent P x) ≤ r/k+1 := by
  have u : r ≤ k*(r/k+1) := by
    have p : 0 < k := by have := P.east.large; omega
    rw [mul_add,mul_one]
    have := Nat.mod_add_div r k
    have := Nat.mod_lt r p
    omega
  exact max_le (cell_displacement _ _ _ ((interval h.east).trans u))
    (max_le (cell_displacement _ _ _ ((interval h.north).trans u))
      (cell_displacement _ _ _ ((interval h.time).trans u)))

theorem level_exists (z : ℤ) (i : ZMod n) :
    ∃ t : ℤ, coordinate i t = z + (i - (z:ZMod n)).valMinAbs := by
  have e : (i.valMinAbs : ZMod n) = ((z + (i - (z:ZMod n)).valMinAbs : ℤ) : ZMod n) := by
    rw [Int.cast_add,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,add_sub_cancel]
  obtain ⟨t,u⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  exact ⟨t,by rw [coordinate,← u,add_sub_cancel]⟩

def level (z : ℤ) (i : ZMod n) := (level_exists z i).choose

theorem level_dist [NeZero n] (z : ℤ) (i : ZMod n) (h : Around r (z:ZMod n) i) :
    Sheets.line.dist (coordinate i (level z i)) z ≤ r := by
  change (coordinate i (level z i) - z).natAbs ≤ _
  rw [level,(level_exists z i).choose_spec,add_sub_cancel_left]
  obtain ⟨a,b,rfl⟩ := h
  rw [add_sub_cancel_left]
  exact (Uneven.Slab.reduction_dist a).trans b

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def nearLift (P : Mesh k N M T n m l) (x : Site) (i : P.Scalar) : Lift P.Scalar :=
  (i,level (parent P x).1 (P.location i).1,
     level (parent P x).2.1 (P.location i).2.1,level (parent P x).2.2 (P.location i).2.2)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem parent_projects (x : Site) :
    P.parentCell (reduce N M T x) =
      (((parent P x).1:ZMod n), ((parent P x).2.1:ZMod m),((parent P x).2.2:ZMod l)) := by
  simp only [Mesh.parentCell,reduce,Partition.owner_cast,parent]

theorem nearLift_dist (x : Site) (i : P.Scalar)
    (h : Rect.Near r (P.parentCell (reduce N M T x)) (P.location i)) :
    Sheets.lattice.dist (Sheets.point P.location (nearLift P x i)) (parent P x) ≤ r := by
  rw [parent_projects] at h
  exact max_le (level_dist _ _ h.east) (max_le (level_dist _ _ h.north) (level_dist _ _ h.time))

end Physical

end KSVacuum.Hessian.Cover

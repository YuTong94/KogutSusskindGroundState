import KSVacuum.CoverKernelFree

/-!
# Distance to a pinned root and diameter estimates in parent units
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

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]


abbrev Support (P : Mesh k N M T n m l) (x : Vert N M T) (s : Slots d) :=
  Args (Vars P) (TreeChart.root x) s

def lifted (x : Vert N M T) (s : Slots d) (a : Support P x s) :=
  labels (free P) (TreeChart.root x) s () a

def reduced (n m l : ℕ) (x : Sheet) : Vert n m l := (x.1,x.2.1,x.2.2)

theorem reduce_dist (x y : Sheet) :
    (Hessian.Grid.torus n m l).dist (reduced n m l x) (reduced n m l y) ≤ Sheets.lattice.dist x y :=
  max_le_max (Uneven.Slab.cycle_dist _ _)
    (max_le_max (Uneven.Slab.cycle_dist _ _) (Uneven.Slab.cycle_dist _ _))

variable (x : Vert N M T) (s : Slots d)

theorem label_distance (a : Support P x s) :
    Sheets.lattice.dist (Sheets.point P.location (lifted P x s a)) (parent P (project 0 0 0 (TreeChart.root x)))
      ≤ reach (TreeChart.root x) s/k+6 :=
  source_dist P _ _ a

theorem local_distance (a : Support P x s) :
    P.siteDist (P.parentCell x) (lifted P x s a).1 ≤ reach (TreeChart.root x) s/k+6 := by
  have e : reduced n m l (parent P (project 0 0 0 (TreeChart.root x))) = P.parentCell x := by
    have z := (parent_projects P (project 0 0 0 (TreeChart.root x))).symm
    rw [reduce_root,root_projects] at z
    exact z
  have u : reduced n m l (Sheets.point P.location (lifted P x s a)) =
      P.location (lifted P x s a).1 := point_reduces P.location _
  have b := (reduce_dist (n:=n) (m:=m) (l:=l) _ _).trans (label_distance P x s a)
  rw [u,e,Grid.sym] at b
  exact b

theorem pair_distance (a b : Support P x s) :
    (Sheets.grid P.location).dist (lifted P x s a) (lifted P x s b) ≤
      2*(reach (TreeChart.root x) s/k+6) := by
  let z := parent P (project 0 0 0 (TreeChart.root x))
  have t := Sheets.lattice.triangle (Sheets.point P.location (lifted P x s a)) z
    (Sheets.point P.location (lifted P x s b))
  rw [Sheets.lattice.sym z _] at t
  rw [two_mul]
  exact t.trans (Nat.add_le_add (label_distance P x s a) (label_distance P x s b))

end Physical

end KSVacuum.Hessian.Cover

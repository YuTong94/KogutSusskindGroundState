import KSVacuum.RegularActionWilson
import KSVacuum.RegularActionRemainder
import KSVacuum.RectTreeFaces

/-!
# Three exact plaquette logarithms in the nonlinear cover trace
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}
open Uneven.Slab.Elliptic.PeriodicGrid.Forms
variable (x : Vert N M T) (j : Fin 3)

def faceAngle := angle
  (U (x,i) * U (x+step i,j) * (U (x,j) * U (x+step j,i))⁻¹)

theorem origin_datum : datum v U a (v.1,i,v.2) = 0 := by
  rw [datum,zero_tree]
  · simp
  intro j _
  fin_cases j <;> simp [displace,origin]

theorem up_datum (t u : ℤ) :
    datum v U a (v.1,2,t,u) = 0 := by
  rw [datum,zero_tree]
  · simp
  intro j h
  change (2 : Fin 3) < j at h
  omega

theorem across_datum : datum v U a (v.1,1,v.2.1+1,v.2.2) = 0 := by
  rw [datum,zero_tree]
  · simp
  intro j h
  change (1 : Fin 3) < j at h
  rw [show j = 2 by omega]
  simp [displace,origin]

theorem horizontal_at :
    horizontal (datum v U a) v.1 v.2.1 v.2.2 = -(faceAngle U 1 (project N M T v) 0 a : ℂ) := by
  rw [horizontal,turn,across_datum,origin_datum,origin_datum]
  simp [datum,chi,loop,ordered,displace,origin,offsetAt,arrive,connector,walk_one,
    advanceAt,faceAngle]

theorem vertical_at (p : i ≠ 2) :
    Energy.Flow.vertical (datum v U a) i v.1 v.2.1 v.2.2 =
      (faceAngle U 2 (project N M T v) i a : ℂ) := by
  rw [Energy.Flow.vertical,origin_datum,jump]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
    simp only [up_datum,sub_zero] <;>
    simp [datum,chi,loop,ordered,displace,origin,offsetAt,arrive,connector,walk_one,
      advanceAt,faceAngle]

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

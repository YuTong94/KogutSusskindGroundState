import KSVacuum.RootedJetGridCounts

/-!
# Uniform comparison of the three-dimensional volumes between arbitrary levels
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
variable {z : ℕ → ℝ} (s : t.Spacings z) (p : 0 < z 0)
  (a : i ≤ n) (b : j ≤ n)

namespace GridRun
include s p

theorem length_le {L R : ℕ → ℕ} {P : ℕ} (a : i ≤ n) (b : j ≤ n)
    (e : (L i:ℝ) * (t.level i).d ≤ P) (f : (P:ℝ) ≤ 2 * R j * (t.level j).d) :
    (L i:ℝ) * z i ≤ 2 * (R j * z j) := by
  have d : (0:ℝ) < (t.level 0).d := by exact_mod_cast (t.level 0).g.large
  apply le_of_mul_le_mul_right _ d
  rw [mul_assoc,mul_assoc (2:ℝ),mul_assoc (R j:ℝ),t.east_units s a,t.east_units s b]
  calc
    _ = ((L i:ℝ) * (t.level i).d) * z 0 := by ring
    _ ≤ (2 * (R j:ℝ) * (t.level j).d) * z 0 := mul_le_mul_of_nonneg_right (e.trans f) p.le
    _ = _ := by ring

theorem volume (a : i ≤ n) (b : j ≤ n) :
    (t.level i).sites * z i ^ 3 ≤ 4 * ((t.level j).sites * z j ^ 3) := by
  have e := t.length_le s p (L := fun i => (t.level i).N) (R := fun i => (t.level i).N) a b
    (axis_period_bounds (t.level i).family.east.toRepeats).1
    (axis_period_bounds (t.level j).family.east.toRepeats).2
  have f := t.length_le s p (L := fun i => (t.level i).M) (R := fun i => (t.level i).M) a b
    (axis_period_bounds (t.level i).family.north.toRepeats).1
    (axis_period_bounds (t.level j).family.north.toRepeats).2
  have ti := t.positive s p a
  have tj := t.positive s p b
  rw [GridLevel.site_count,GridLevel.site_count]
  calc
    _ = ((t.level i).N * z i) * ((t.level i).M * z i) * ((t.level i).T * z i) := by ring
    _ ≤ (2*((t.level j).N * z j)) * (2*((t.level j).M * z j)) * ((t.level i).T * z i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul e f (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [t.time_length s a,← t.time_length s b]; ring

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh

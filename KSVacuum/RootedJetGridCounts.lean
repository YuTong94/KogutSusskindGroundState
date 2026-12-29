import KSVacuum.RootedJetGridSteps

/-!
# Comparison of microscopic and blocked counts on a repeated spatial axis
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

theorem axis_period_bounds {d m N : ℕ} {g : AxisMap d} (h : g.Repeats m N) :
    (m:ℝ) * d ≤ N ∧ (N:ℝ) ≤ 2 * m * d := by
  have u (r : ℕ) : (r:ℤ)*d ≤ g.t (0+r)-g.t 0 ∧
      g.t (0+r)-g.t 0 ≤ 2*r*d := by
    induction r with
    | zero => simp
    | succ r ih =>
      have z := g.span (0+r)
      rw [Nat.cast_succ,← add_assoc]
      constructor <;> linarith only [ih.1,ih.2,z.1,z.2]
  have v := u m
  rw [h.knot,add_sub_cancel_left] at v
  exact_mod_cast v

theorem GridLevel.site_count (U : GridLevel X Y c B β) :
    U.sites = (U.N:ℝ) * U.M * U.T := by
  simp [GridLevel.sites,Vert,ZMod.card,mul_assoc]

namespace GridRun
include s

theorem east_units (a : i ≤ n) : z i * (t.level 0).d = z 0 * (t.level i).d := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have d : (t.level (i+1)).d = (t.level i).d * (t.move i a).k := (t.move i a).step.east.units
    rw [s i a,d,Nat.cast_mul,←mul_assoc,←ih (Nat.le_of_lt a)]
    ring

theorem time_length (a : i ≤ n) : (t.level i).T * z i = (t.level 0).T * z 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have d : (t.level i).T = (t.level (i+1)).T * (t.move i a).k := (t.move i a).step.input.grids.count
    rw [← ih (Nat.le_of_lt a),s i a,d,Nat.cast_mul,mul_assoc]

include p in
theorem positive (a : i ≤ n) : 0 < z i := by
  induction i with
  | zero => exact p
  | succ i ih =>
    rw [s i a]
    exact mul_pos (by exact_mod_cast (t.move i a).P.east.axis.large) (ih (Nat.le_of_lt a))

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh

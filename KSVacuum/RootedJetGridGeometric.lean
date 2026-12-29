import KSVacuum.RootedJetGridVolume

/-!
# Growth of the spacings and the sum of propagated fourth-order errors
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

theorem GridLevel.sites_pos (U : GridLevel X Y c B β) : 0 < U.sites := by
  rw [U.site_count]
  have := NeZero.pos U.N
  have := NeZero.pos U.M
  have := NeZero.pos U.T
  positivity

namespace GridRun
include s p

theorem twice (a : i < n) : 2 * z i ≤ z (i+1) := by
  rw [s i a]
  have b : (2:ℝ) ≤ (t.move i a).k := by
    exact_mod_cast (show 2 ≤ (t.move i a).k by have := (t.move i a).P.east.large; omega)
  exact mul_le_mul_of_nonneg_right b (t.positive s p a.le).le

theorem growing (a : i ≤ j) (b : j ≤ n) : z i ≤ z j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]
  | succ j ih =>
    rcases a.eq_or_lt with rfl|d
    · exact le_rfl
    have e := Nat.le_of_lt_succ d
    have f := ih e (Nat.le_of_lt b)
    linarith only [f,t.twice s p b,t.positive s p (Nat.le_of_lt b)]

theorem sum_spacing (a : i ≤ n) : ∑ j ∈ range i, z j ≤ z i := by
  induction i with
  | zero => simpa only [range_zero,sum_empty] using p.le
  | succ i ih =>
    rw [sum_range_succ]
    linarith only [ih (Nat.le_of_lt a),t.twice s p a]

theorem cost_at (e : i ≤ j) (b : j ≤ n) {W D : ℝ} (d : 0 ≤ D) (h : W ≤ D) :
    W * (t.level i).sites * z i ^ 4 ≤ (4 * D * (t.level j).sites * z j ^ 3) * z i := by
  have pi := (t.positive s p (e.trans b)).le
  have x := (t.level i).sites_pos
  calc
    _ ≤ D * (t.level i).sites * z i ^ 4 := by gcongr
    _ = D * ((t.level i).sites * z i ^ 3) * z i := by ring
    _ ≤ D * (4 * ((t.level j).sites * z j ^ 3)) * z i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (t.volume s p (e.trans b) b) d) pi
    _ = _ := by ring

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.CoverKernelRunChoose
import KSVacuum.WeakSchedule

/-!
# Matching the exact weak-scale cutoff and the physical grid run
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RunPlan
variable {N q l m n j i : ℕ} {hm : 1 < m} {x z b : ℝ}

theorem grid_shape (g : Weak.GridAt m hm N x b q) (large : 100 ≤ m)
    (r : 8 < Weak.R x) (size : (m:ℝ)^2 * Weak.R x^2 ≤ N) :
    32*m ≤ N ∧ q < N ∧ x / ((m:ℝ) * Weak.R x^2) < b := by
  have t : (32:ℝ) ≤ m := by exact_mod_cast (show 32 ≤ m by omega)
  have w : 1 ≤ Weak.R x^2 := by nlinarith
  have f : (32:ℝ)*m ≤ N :=
    (show (32:ℝ)*m ≤ (m:ℝ)^2 by nlinarith).trans
      ((le_mul_of_one_le_right (sq_nonneg _) w).trans size)
  have d := g.count.trans_le
    ((mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith)
      (sq_nonneg (Weak.R x))).trans size)
  refine ⟨by exact_mod_cast f,by exact_mod_cast d,?_⟩
  have u : 0 < Weak.R x := by linarith
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [← mul_assoc]
  exact g.lower

/-- The same terminal count and spacing used by the weak-scale
spectral comparison, for any admissible terminal time count. -/
theorem of_grid (g : Weak.GridAt m hm N x b q) (large : 100 ≤ m)
    (r : 8 < Weak.R x) (size : (m:ℝ)^2 * Weak.R x^2 ≤ N)
    (p : 0 < l) (e : 2 ∣ l) :
    ∃ i < Plan.levels m N, RunPlan N q l m (firstPitch m N) i ∧
      (Plan.manuscript m hm N).2.factor q = firstPitch m N * m^i ∧
      spacing m (firstPitch m N) (x/N) (i+1) = b := by
  have h := grid_shape g large r size
  exact of_terminal large h.1 p e h.2.1 g.cut.toTerminal

theorem shrinking_plan (large : 100 ≤ m) (hx : 0 < x)
    (r : 8 < Weak.R x) (size : (m:ℝ)^2 * Weak.R x^2 ≤ N)
    (p : 0 < l) (e : 2 ∣ l) :
    ∃ q b, Weak.GridAt m hm N x b q ∧ x / ((m:ℝ)*Weak.R x^2) < b ∧ b ≤ x / Weak.R x^2 ∧
      ∃ i < Plan.levels m N, RunPlan N q l m (firstPitch m N) i ∧
        (Plan.manuscript m hm N).2.factor q = firstPitch m N * m^i ∧
        spacing m (firstPitch m N) (x/N) (i+1) = b := by
  obtain ⟨q,b,g⟩ := Weak.grid_exists hm hx r size
  exact ⟨q,b,g,(grid_shape g large r size).2.2,g.cut.le,of_grid g large r size p e⟩

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh

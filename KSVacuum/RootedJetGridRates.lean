import KSVacuum.RootedJetGridLimit

/-!
# Decreasing the exponent for an initial periodic interaction list
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {U V W : GridLevel X Y c B β} (h : GridMove U V)
  (p : 0 < α) (b : 0 ≤ A) (sz : h.Fits α A)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
variable {G : Entries} {j r : ℕ}
variable (u : U.Invariant G) (a : Series.Admissible G α A)
  (hr : r ∈ rowDegrees j) {H K : ℝ}
open Real Finset
variable {τ : ℝ}

theorem controlled_rate {F : Coefficient r} (a : Controlled F τ H) (e : α ≤ τ) :
    Controlled F α H := by
  apply controlled_of_finset
  intro v s
  refine le_trans (sum_le_sum fun I _ => ?_) (controlled_finset a v s)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))) (abs_nonneg _)

theorem admissible_rate (a : Series.Admissible G τ H) (e : α ≤ τ) :
    Series.Admissible G α H := fun j r l d => controlled_rate (a j r l d) e

end KSVacuum.Haar.Forest.Rect.Mesh

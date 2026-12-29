import KSVacuum.WeakMaxwellLocal
import KSVacuum.WeakMaxwellSpatial

/-!
# The terminal twisted Maxwell form and its uniform lower bound
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))
variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c γ J K B β : ℝ} {D : Responses g f c}

open Coordinates

variable [NeZero L]

/-- The angle-unit quadratic form, with the time twist lifted before the cell evaluation. -/
def F (hl : 0 < L) (D : Responses g f c) (b : ℝ) (Ω : GroupQ) (z : Space hl (Fin n)) :=
  (∑ x : Vert L L n, cell hl D Ω z (root x)) / b

theorem linear_trace (p : g.Repeats L X) (q : f.Repeats L Y)
    (s : CompleteGrid g f c B β) (h : 0 < c) (u : Assignment D γ J K) :
    (∑ j, (layers hl (finRotate n) (spin Ω)).fieldCost z j) ≤
      3*K*225 * ∑ x : Vert L L n, cell hl D Ω z (root x) := by
  simp only [cost_sum]
  rw [sites_sum (cost hl Ω z),mul_assoc (3*K),← patch_sum hl Ω z p q s h,mul_sum]
  exact sum_le_sum fun x _ => local_trace hl Ω z u (sitesEquiv L n x).1 (root x).2

theorem maxwell (p : g.Repeats L X) (q : f.Repeats L Y)
    (s : CompleteGrid g f c B β) (h : 0 < c) (u : Assignment D γ J K) (r : 0 < γ)
    {x b C : ℝ} (hb : 0 < b) (v : b ≤ x) (C₀ : 0 ≤ C) (C₁ : 3*K*225 ≤ C) :
    Maxwell hl (finRotate n) (spin Ω) x C (F (n := n) hl D b Ω) where
  continuous := (continuous_finsetSum _ fun x _ => cell_cont hl Ω u r (n := n) (root x)).div_const _
  half z := by
    simp only [F,cell_scale,← Finset.mul_sum]
    ring
  coercive z := by
    refine (linear_trace hl Ω z p q s h u).trans ?_
    have a : 0 ≤ ∑ x : Vert L L n, cell hl D Ω z (root x) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => u.positive _ _ (data_bounded ..)
    rw [F,← mul_div_assoc,le_div_iff₀ hb,mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right C₁ hb.le).trans (mul_le_mul_of_nonneg_left v C₀)) a

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

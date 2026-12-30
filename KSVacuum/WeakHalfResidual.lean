import KSVacuum.WeakMaxwellEvaluation
import KSVacuum.VarianceSymmetryTerminal
import KSVacuum.ChartOffset

/-!
# Terminal action comparison with the angular words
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

def wordResidual (α A B β E V b d : ℝ) :=
  E + Mesh.terminalPrice α A 1 * V * b^leftover +
    (wordPrice β B * V)*(cutPrice*d^3)/b

variable [NeZero L] {b d α A E S : ℝ} {G : Series.Entries}

theorem angular_residual (s : Assignment D (Mesh.rateOf β) (Mesh.matrixPrice B β) K)
    (p : 0 < Mesh.rateOf β) (hb : 0 < b) (hu : b ≤ 1) (ha : 0 < α)
    (h : Series.Admissible G α A)
    (q : Mesh.Round (chartLinks hl Ω z) (Mesh.threshold 1 b))
    (e : |S - Series.action D G b (chartLinks hl Ω z)| ≤ E)
    (hd : 0 ≤ d) (bound : ∀ i, ‖letter hl Ω z i‖ ≤ d) :
    |S - (terms hl Ω z s p).eval (angularLog ∘ word)/b| ≤
      wordResidual α A B β E (Fintype.card (Vert L L n)) b d := by
  let t := terms hl Ω z s p
  have r := Mesh.terminal_action q ha hb hu h D
  rw [← eval_clipped hl Ω z s p,mul_comm b⁻¹,← div_eq_mul_inv] at r
  have u := eval_cutoff t hd (terms_bounded hl Ω z s p bound)
  refine (abs_sub_le S (t.eval clipped / b) _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add e r)) ?_)
  rw [← sub_div,abs_div,abs_of_pos hb]
  exact div_le_div_of_nonneg_right (u.trans (mul_le_mul_of_nonneg_right
    (terms_budget hl Ω z s p) (mul_nonneg cutPrice_nonneg (pow_nonneg hd _)))) hb.le

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

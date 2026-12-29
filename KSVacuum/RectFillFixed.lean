import KSVacuum.RectFillCompare
import KSVacuum.ForestFrames
import KSVacuum.ForestStability

/-!
# A volume-independent bound on all fixed child links relative to the reference
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

def gaugeCost (k : ℕ) := (2*(3*(k:ℝ)+1)+1) * (8*(k+1:ℝ)^2)

theorem gaugeCost_pos (k : ℕ) : 0 < gaugeCost k := by unfold gaugeCost; positivity

namespace Mesh
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem fixed_cellFrame :
    P.routing.fixed (changeFrame U (P.cellFrame U)) = P.routing.fixed U := by
  rw [show changeFrame U (P.cellFrame U) = P.routing.act U (P.cellFrame U) from rfl]
  refine P.routing.fixed_unchanged U (P.cellFrame U) ?_
  intro x h
  have w := (P.anchor_iff x).mp ((P.height_zero x).mp h)
  rw [w]
  exact P.cellFrame_anchor _

theorem fixed_close (c : Curvature U δ) (e : Edge N M T) :
    dist (P.routing.fixed U e) (P.routing.fixed (P.reference (P.block U)) e) ≤
      gaugeCost k * δ := by
  have h := c.nonneg
  have b (v) : P.forest.d v ≤ 3*k+1 := P.height_bound v
  have q := P.routing.fixed_dist b (show 0 ≤ 8*(k+1:ℝ)^2*δ by positivity)
    (P.frame_compare c) e
  rw [fixed_cellFrame] at q
  simpa only [gaugeCost,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_assoc] using q

end Mesh

end KSVacuum.Haar.Forest.Rect

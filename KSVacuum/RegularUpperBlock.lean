import KSVacuum.RegularActionWilson
import KSVacuum.RectLocalBlock
import KSVacuum.RectForestCount

/-!
# The full Wilson cost after one exact block is controlled on every field
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open TreeChart.RegularAction Folding
variable {k n m l N M T : ℕ} [NeZero n] [NeZero m] [NeZero l]
  [NeZero N] [NeZero M] [NeZero T]
variable (P : Mesh k N M T n m l) (U : Edge N M T → GroupQ)

def faceRadius (k : ℕ) := 4 * (((k+1)*1 + (3*k+1))+1) + 2

def blockPrice (k : ℕ) := 9 * (17 * (k+1:ℝ)^2)^2 * (2*(faceRadius k:ℝ)+1)^3

theorem blockPrice_pos (k : ℕ) : 0 < blockPrice k := by unfold blockPrice; positivity

/-- Fold around the anchor of a single parent plaquette. The block is local
even on the singular branch, so no curvature hypothesis is needed. -/
theorem block_face (v : Vert n m l) (i j : Fin 3) :
    face (P.block U) v i j ^ 2 ≤ (17 * (k+1:ℝ)^2)^2 *
      windowSum (squares U) (faceRadius k) (P.anchor v) := by
  let r := (k+1)*1 + (3*k+1)
  let W := links U (P.anchor v) (r+1)
  let w := windowSum (squares U) (faceRadius k) (P.anchor v)
  have p : 0 ≤ w := (squares_nonneg U _).trans
    (window_member (squares_nonneg U) (.refl _))
  have h : Curvature W (√w) := pull_curvature U (x := P.anchor v) (r := r+1)
    (local_sqrt U _ _) (sqrt_nonneg _)
  have a : Agree v 1 (P.block U) (P.block W) := P.block_around v (agrees U)
  have f : face (P.block U) v i j = face (P.block W) v i j := by
    rw [face,face,a.center i,a.center j,a (v+step i,j) (near_add i),a (v+step j,i) (near_add j)]
  rw [f]
  have q := pow_le_pow_left₀ (show 0 ≤ face (P.block W) v i j from dist_nonneg)
    ((P.block_curvature h).face v i j) 2
  rwa [mul_pow,sq_sqrt p] at q

theorem block_squares (v : Vert n m l) :
    squares (P.block U) v ≤ 9 * (17 * (k+1:ℝ)^2)^2 *
      windowSum (squares U) (faceRadius k) (P.anchor v) := by
  conv_lhs => unfold squares
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => P.block_face U v i j))) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem block_wilson : wilson (P.block U) ≤ blockPrice k * wilson U := by
  let g := windowSum (squares U) (faceRadius k)
  have t : (∑ v, g (P.anchor v)) ≤ ∑ x, g x := by
    rw [← sum_image (f := g) P.anchor_inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      (squares_nonneg U x).trans (window_member (squares_nonneg U) (.refl _))
  rw [wilson,wilson,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((sum_le_sum fun v _ => P.block_squares U v).trans ?_)
    (by norm_num)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans ?_
  unfold g blockPrice
  rw [window_total]
  exact le_of_eq (by ring)

end KSVacuum.Haar.Forest.Rect.Mesh

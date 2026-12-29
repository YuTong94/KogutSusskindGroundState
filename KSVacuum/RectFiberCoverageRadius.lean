import KSVacuum.RectFiberDeviation

/-!
# A common positive curvature tolerance for reconstruction
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}
open scoped ENNReal
open Set
variable (w : Window k) {φ : (Edge N M T → GroupQ) → ℝ≥0∞}
variable {U : Edge N M T → GroupQ}

structure Window.Small (w : Window k) (δ : ℝ) : Prop where
  distance : gaugeCost k * δ < Chart.width/4
  residual : angleCost k * δ < w.free
  pivot : angleCost k * δ < w.star.radius

theorem Window.small_mono (h : w.Small δ) (q : ε ≤ δ) : w.Small ε := by
  have a := mul_le_mul_of_nonneg_left q (angleCost_pos k).le
  exact ⟨(mul_le_mul_of_nonneg_left q (gaugeCost_pos k).le).trans_lt h.distance,
    a.trans_lt h.residual,a.trans_lt h.pivot⟩

theorem Window.child_radius :
    ∃ δ : ℝ, 0 < δ ∧ w.Small δ ∧ 17 * (k+1:ℝ)^2 * δ < w.parent := by
  have g := gaugeCost_pos k
  have a := angleCost_pos k
  have p : 0 < 17 * (k+1:ℝ)^2 := by positivity
  let d := min (Chart.width/4 / gaugeCost k) (min (w.free / angleCost k)
    (min (w.star.radius / angleCost k) (w.parent / (17 * (k+1:ℝ)^2))))
  have v := Chart.width_pos
  have t := w.box.pos
  have u := w.star.positive
  have b := w.parent_pos
  have hd : 0 < d := by unfold d; positivity
  have h := half_lt_self hd
  unfold d at h
  simp only [lt_min_iff,lt_div_iff₀ g,lt_div_iff₀ a,lt_div_iff₀ p] at h
  refine ⟨d/2,half_pos hd,⟨?_,?_,?_⟩,?_⟩
  · rw [mul_comm]
    exact h.1
  · rw [mul_comm]
    exact h.2.1
  · rw [mul_comm]
    exact h.2.2.1
  rw [mul_comm]
  exact h.2.2.2

def Window.child := Classical.choose w.child_radius

theorem Window.child_pos : 0 < w.child := (Classical.choose_spec w.child_radius).1

theorem Window.small : w.Small w.child := (Classical.choose_spec w.child_radius).2.1

theorem Window.coarsen : 17 * (k+1:ℝ)^2 * w.child < w.parent :=
  (Classical.choose_spec w.child_radius).2.2

end KSVacuum.Haar.Forest.Rect.Mesh

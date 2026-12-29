import KSVacuum.MorseJacobian

/-!
# Dimension independent nested radii for the Gaussian coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid I} {Q : (I → ℝ) → Mat I} {E A W : (I → ℝ) → ℝ} {r : WithTop ℕ∞}

def cutScale (V α c M R : ℝ) (k : ℕ) :=
  R/(1+4*rootCost V α c M k)

def integrationScale (V α c M R L : ℝ) (k : ℕ) :=
  min R ((cutScale V α c M R k / 2)/(1+↑(directCost V α c M R L k).toNNReal))

theorem integration_le : integrationScale V α c M R L k ≤ R := min_le_left _ _

namespace Family
variable (h : Family G α c M V k R L Q)
include h

omit [DecidableEq I] in
theorem cutScale_pos (hR : 0 < R) : 0 < cutScale V α c M R k := by
  have p := h.center.rootCost_nonneg h.volume k
  unfold cutScale
  positivity

omit [DecidableEq I] in
theorem integration_pos (hR : 0 < R) : 0 < integrationScale V α c M R L k := by
  have p := h.cutScale_pos hR
  unfold integrationScale
  positivity

theorem small_image :
    chart Q '' closedBall 0 (integrationScale V α c M R L k) ⊆
      closedBall 0 (cutScale V α c M R k/2) := by
  rintro _ ⟨x,hx,rfl⟩
  have y := h.chart_lipschitz.dist_le_mul _ (closedBall_subset_closedBall integration_le hx)
    0 (mem_closedBall_self h.radius)
  rw [chart_zero] at y
  apply y.trans
  rw [mem_closedBall,integrationScale,le_min_iff] at hx
  have j := (le_div_iff₀ (by positivity)).mp hx.2
  nlinarith only [j,dist_nonneg (x := x) (y := 0)]

theorem inner_preimage (hs : Small V α c M k L R) (hR : 0 < R)
    {w : I → ℝ} (hw : w ∈ closedBall 0 (2*cutScale V α c M R k)) :
    ∃ x ∈ ball 0 R, chart Q x = w := by
  have p := h.center.rootCost_nonneg h.volume k
  rw [mem_closedBall,dist_zero_right] at hw
  have u := h.cutScale_pos hR
  have e : cutScale V α c M R k*(1+4*rootCost V α c M k) = R := by
    rw [cutScale,div_mul_cancel₀ _ (by positivity)]
  have b : 2*rootCost V α c M k*‖w‖ < R := by
    nlinarith only [u,e,mul_le_mul_of_nonneg_left hw p]
  obtain ⟨x,⟨hx,d⟩,_⟩ := (h.inverse hs).2.1 w b.le
  have v := (h.inverse hs).2.2 x hx 0 (mem_closedBall_self h.radius)
  rw [chart_zero,d,sub_zero,sub_zero] at v
  exact ⟨x,by rw [mem_ball,dist_zero_right]; exact v.trans_lt b,d⟩

end Family

end KSVacuum.Hessian

import KSVacuum.LocalJetLog

/-!
# Logarithmic volume distortion of a spatially controlled change of variables
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

variable {I : Type} [Fintype I] {x : I → ℝ} {s n : ℕ}
  {G : Grid I} {F : (I → ℝ) → I → ℝ} {f : (I → ℝ) → ℝ}
  {α β B L R V c M : ℝ}

def chartLogRate (V α B L : ℝ) (s n : ℕ) := logRate (jacInvRate V α B L s (n+1)/2)
def chartLogCost (V α B L : ℝ) (s n : ℕ) :=
  logCost V (jacInvRate V α B L s (n+1)/2) B (jacCost V α B L s (n+1)) s n

namespace ChartTest
variable (h : ChartTest G α B L R V s (n+1) F)
include h

theorem log_positive : 0 < chartLogRate V α B L s n :=
  log_rate (half_pos h.inverse_rate.1)

theorem log_nonneg : 0 ≤ chartLogCost V α B L s n :=
  log_cost h.volume h.cost h.inverse_cost (half_pos h.inverse_rate.1) s n

theorem log_spatial [DecidableEq I] (a : x ∈ ball 0 R) :
    Spatial G (chartLogRate V α B L s n) (n+1) (chartLogCost V α B L s n) x
      (logD (jacD F)) := by
  have t := h.inverse_rate
  exact log_test (half_pos h.rate) h.geometry h.volume (isOpen_ball.mem_nhds a)
    (fun y hy => (h.forward y hy).jacobian) h.cost h.inverse_cost (fun _ hy => h.nonsingular hy)
    (half_pos t.1) (div_le_div_of_nonneg_right t.2 (by norm_num))
    ((h.inverse_matrix a).weaken h.inverse_cost (half_le_self t.1.le) (Nat.le_succ n) le_rfl)

end ChartTest

end KSVacuum.Hessian.Coordinates

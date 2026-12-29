import KSVacuum.RegularActionLower
import KSVacuum.RegularUpperReady

/-!
# Uniform weak-spacing regime for the full nonlinear inequalities
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Mesh
variable {α C γ J K ρ : ℝ}

theorem threshold_small (h : 0 < ρ) (w : 0 < K) :
    Weak.small (fun z => Small α C γ J K (threshold ρ z)) := by
  have a := child_small ρ (show 0 < Chart.width/8 by have := Chart.width_pos; positivity)
  have b := child_small ρ zero_lt_one
  have c := power_small Weak.eta_pos (frameCost γ J K * ρ) (half_pos zero_lt_one)
  have d := power_small Weak.eta_pos (interactionCost α C * ρ) (coefficient_pos w)
  apply (a.and (b.and (c.and d))).mono
  rintro z q _ ⟨m,n,r,t⟩
  rw [mul_assoc] at r t
  refine ⟨m.trans_lt (by linarith only [Chart.width_pos]),n,?_,t⟩
  rw [sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right r (threshold_pos h q).le).trans
    (mul_le_of_le_one_right (half_pos zero_lt_one).le n)

def ReadyBounds (α C B β ρ z : ℝ) :=
  z ≤ 1 ∧ MomentReady ρ z ∧
    Small α C (rateOf β) (matrixPrice B β) (8192*B) (threshold ρ z)

theorem bounds_eventually {B β : ℝ} (h : 0 < ρ) (p : 0 < B) :
    Weak.small (ReadyBounds α C B β ρ) :=
  ((moment_small h).and (threshold_small h (by positivity))).mono
    (fun _ _ u r => ⟨u.le,r⟩)

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

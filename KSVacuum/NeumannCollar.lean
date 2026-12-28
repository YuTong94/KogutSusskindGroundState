import KSVacuum.NeumannSource
import KSVacuum.ChartDescent

/-!
# Selecting a logarithmic collar and the two window widths
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open Hessian Cube Filter Topology
variable {α c M C V b a A r : ℝ} {k : ℕ}

def thin (α c M V : ℝ) (k : ℕ) (b : ℝ) :=
  b / (3 + 2 * shift α c M M V k)

theorem shift_nonneg (hc : 0 < c) (hC : 0 ≤ C) : 0 ≤ shift α c M C V k :=
  mul_nonneg (mul_nonneg (by positivity) hC) (budget_nonneg ..)

theorem thin_pos (hc : 0 < c) (hM : 0 ≤ M) (hb : 0 < b) :
    0 < thin α c M V k b := by
  have e : 0 ≤ shift α c M M V k := shift_nonneg hc hM
  unfold thin
  positivity

theorem thin_eq (hc : 0 < c) (hM : 0 ≤ M) :
    (3 + 2 * shift α c M M V k) * thin α c M V k b = b := by
  have e : 0 ≤ shift α c M M V k := shift_nonneg hc hM
  exact mul_div_cancel₀ _ (by positivity)

theorem width_control (hc : 0 < c) (hM : 0 ≤ M) (hb : 0 < b) (hr : 0 < r)
    (ha : a = thin α c M V k b) :
    max (width (2*a) r) (shift α c M (width (2*a) r*M) V k + width a r) ≤ width b r := by
  have e : 0 ≤ shift α c M M V k := shift_nonneg hc hM
  have z : 0 < a := ha.symm ▸ thin_pos hc hM hb
  have f : (3 + 2 * shift α c M M V k) * a = b := ha.symm ▸ thin_eq hc hM
  have g : shift α c M (width (2*a) r*M) V k =
      (2 * shift α c M M V k * a) * r ^ η := by unfold shift width; ring
  rw [g]
  unfold width
  rw [← add_mul]
  apply max_le <;> apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hr _).le <;>
    linarith [mul_nonneg e z.le]

/-- After dividing by r, the locality loss is bounded by r⁴. Before
division this gives enough room for the smaller source window. -/
theorem collar_small (hr : 0 < r) (hu : r ≤ 1) {s : ℝ} (h : 5 ≤ s/2*A) :
    attenuation s (A*log (1/r)) ≤ r * r ^ η := by
  have f := (inv_mul_le_iff₀ hr).mp (collar_cost hr hu h)
  apply f.trans
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [← rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hr hu (by norm_num [η])

end KSVacuum.Neumann

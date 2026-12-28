import KSVacuum.CellPrefix
import KSVacuum.NormalShift

/-!
# One finite digit and errors in its implemented probability list
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace KSVacuum.Initialization

variable {β : Type} [Fintype β]

structure Law (β : Type) [Fintype β] where
  mass : β → ℝ
  pos : ∀ b, 0 ≤ mass b
  total : ∑ b, mass b = 1

namespace Law

def test (p : Law β) (f : β → ℝ) := ∑ b, p.mass b * f b

def error (p q : Law β) := ∑ b, |p.mass b - q.mass b|

theorem test_bound (p : Law β) {f : β → ℝ} (h : ∀ b, |f b| ≤ 1) : |p.test f| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq p.total)
  intro b _
  rw [abs_mul,abs_of_nonneg (p.pos b)]
  exact mul_le_of_le_one_right (p.pos _) (h _)

theorem change (p q : Law β) {f : β → ℝ} (h : ∀ b, |f b| ≤ 1) :
    |p.test f - q.test f| ≤ p.error q := by
  rw [test,test,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro b _
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h _)

end Law

namespace Cells
variable [MeasurableSpace β] [MeasurableSingletonClass β] {w : ℝ} (c : Cells β w)

def digitLaw (m : ℝ) (v : ℝ≥0) : Law β where
  mass b := ((gaussianReal m v).map c.digit).real {b}
  pos _ := measureReal_nonneg
  total := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := gaussianReal m v) c.label.aemeasurable).mpr inferInstance
    simp

theorem test_eq (m : ℝ) (v : ℝ≥0) (f : β → ℝ) (hf : ∀ b, |f b| ≤ 1) :
    (c.digitLaw m v).test f = ∫ x, f (c.digit x) ∂gaussianReal m v := by
  have g : Measurable f := measurable_of_finite _
  have h : Integrable f ((gaussianReal m v).map c.digit) := Integrable.of_bound
    g.aestronglyMeasurable 1 (ae_of_all _ (by simpa only [Real.norm_eq_abs] using hf))
  rw [← integral_map c.label.aemeasurable g.aestronglyMeasurable,integral_fintype h]
  rfl

theorem one_digit {p : Law β} {m y δ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hp : p.error (c.digitLaw m v) ≤ δ) (f : β → ℝ) (hf : ∀ b, |f b| ≤ 1) :
    |p.test f - ∫ x, f (c.digit x) ∂gaussianReal y v| ≤ δ + 2 * (|m-y| / Real.sqrt v) := by
  apply (abs_sub_le _ ((c.digitLaw m v).test f) _).trans
  apply add_le_add ((Law.change _ _ hf).trans hp)
  rw [c.test_eq m v f hf]
  exact shift_test _ _ hv (fun x => f (c.digit x)) ((measurable_of_finite f).comp c.label)
    (fun _ => hf _)

end Cells
end KSVacuum.Initialization

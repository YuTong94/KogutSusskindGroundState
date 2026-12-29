import KSVacuum.BandStep
import KSVacuum.ScaleLoss
import KSVacuum.SlabMass

/-!
# From local comparisons to two-plane minorization

Finish the measure argument for an arbitrary finite sequence of spaces.
Different label sets and field spaces are allowed at every scale.
-/

noncomputable section
open MeasureTheory Real Set Finset
open scoped ENNReal
namespace KSVacuum.Bands

def discount (D : ℝ) := ENNReal.ofReal (exp (-D))

theorem discount_mul (D E : ℝ) : discount (D+E) = discount D * discount E := by
  rw [discount, neg_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  rfl

theorem iterate {T B : ℕ → Type*} [∀ i, MeasurableSpace (T i)]
    [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
    [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableEq (B i × B i)]
    (X : ∀ i, Stage (T i) (B i)) (n : ℕ) {D L : ℝ} {l : ℕ → ℝ}
    (h0 : (X 0).Dominates (discount D))
    (hk : ∀ i, i < n → (X i).Descent (X (i+1)) (discount (l i)))
    (hl : ∑ i ∈ range n, l i ≤ L) :
    (X n).Dominates (discount (D+L)) := by
  have e : (X n).Dominates (discount (D + ∑ i ∈ range n, l i)) := by
    clear hl
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, discount_mul]
      exact Stage.descend (ih (fun i h => hk i (by omega))) (hk n (by omega))
  intro A
  refine le_trans ?_ (e A)
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))) _

namespace Stage
variable {T B : Type*} [MeasurableSpace T] [MeasurableSpace B] {X : Stage T B}

theorem real_rectangle {D : ℝ} (h : X.Dominates (discount D))
    {A C : Set B} (ha : MeasurableSet A) (hc : MeasurableSet C) :
    exp (-D) * (X.source.real (X.left ⁻¹' A) * X.source.real (X.right ⁻¹' C)) ≤
      X.target.real (X.band ⁻¹' (A ×ˢ C)) := by
  have e := ENNReal.toReal_mono (measure_ne_top _ _) (rectangle h ha hc)
  simpa only [Measure.real, discount, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]
    using e

/-- U and V bound the log density distortions from reference laws to
the normalized physical measure. The two source factors both cost U. -/
theorem joins {μ : Measure B} (r s : Transfer.Rows μ) {Q D U V : ℝ}
    (hq : 0 < Q) (h : X.Dominates (discount D))
    (hs : ∀ A, MeasurableSet A → r.marginal A / Q ≤ exp U * X.source.real (X.left ⁻¹' A))
    (hs' : ∀ A, MeasurableSet A → s.marginal A / Q ≤ exp U * X.source.real (X.right ⁻¹' A))
    (ht : ∀ A C, MeasurableSet A → MeasurableSet C →
      exp (-V) * X.target.real (X.band ⁻¹' (A ×ˢ C)) ≤ r.joint A C / Q) :
    r.Joins Q (exp (-(D+2*U+V))) s := by
  intro A C hA hC
  have ha : 0 ≤ r.marginal A / Q := div_nonneg (r.marginal_nonneg _) hq.le
  have hc : 0 ≤ s.marginal C / Q := div_nonneg (s.marginal_nonneg _) hq.le
  have e := mul_le_mul (hs A hA) (hs' C hC) hc (ha.trans (hs A hA))
  have k : exp (-(D+2*U+V)) * exp U * exp U = exp (-V) * exp (-D) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans
    ((le_trans ?_ (mul_le_mul_of_nonneg_left (real_rectangle h hA hC) (exp_pos (-V)).le)).trans
      (ht A C hA hC))
  rw [← mul_assoc (exp (-V)), ← k]
  exact le_of_eq (by ring)

end Stage
end KSVacuum.Bands

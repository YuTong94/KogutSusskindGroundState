import KSVacuum.MehlerTwist

/-!
# Uniform trace bounds before averaging over the closure
-/

noncomputable section
open MeasureTheory Real Finset Filter
namespace KSVacuum.Oscillator.Mehler
variable {s t c u : ℝ}
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {δ : ℝ}
variable {O : (ι → ℝ) → ι → ℝ}

def twisted (w : ι → ℝ) (δ t : ℝ) (O : (ι → ℝ) → ι → ℝ) :=
  ∫ x, productKernel w δ t x (O x)

theorem twisted_int (hw : ∀ i, 0 < w i) (hd : 0 < δ) (ht : 0 < t)
    (h : Preserves w O) (hm : Measurable O) :
    Integrable (fun x => productKernel w δ t x (O x)) := by
  have e := integrable_ends hw hd ht (by norm_num : (1:ℝ)^2 = 1)
  simp only [one_smul] at e
  apply e.mono' (measurable measurable_id' hm _ _ _).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [norm_of_nonneg (positive hw hd ht x _).le]
    exact (sandwich hw hd ht h x).2

theorem integral_bounds (hw : ∀ i, 0 < w i) (hd : 0 < δ) (ht : 0 < t)
    (h : Preserves w O) (hm : Measurable O) :
    (∏ i, join (t*w i) (-1)) ≤ twisted w δ t O ∧
      twisted w δ t O ≤ ∏ i, join (t*w i) 1 := by
  have e := twisted_int hw hd ht h hm
  rw [← ends hw hd ht (by norm_num : (-1:ℝ)^2 = 1),← ends hw hd ht (by norm_num : (1:ℝ)^2 = 1)]
  constructor
  · exact integral_mono (integrable_ends hw hd ht (by norm_num)) e fun x =>
      by simpa only [neg_one_smul] using (sandwich hw hd ht h x).1
  · exact integral_mono e (integrable_ends hw hd ht (by norm_num)) fun x =>
      by simpa only [one_smul] using (sandwich hw hd ht h x).2

theorem vacuum (w : ι → ℝ) (t : ℝ) :
    ∏ i, exp (-(t*w i)/2) = exp (-t*((∑ i, w i)/2)) := by
  rw [← exp_sum,← Finset.sum_div,sum_neg_distrib,← Finset.mul_sum]
  congr 1
  ring

theorem returns (hw : ∀ i, 0 < w i) (hd : 0 < δ) (ht : 0 < t)
    (h : Preserves w O) (hm : Measurable O) :
    exp (-t*((∑ i, w i)/2))/partition w t ≤ twisted w δ t O ∧
      twisted w δ t O ≤ exp (-t*((∑ i, w i)/2))*partition w t := by
  obtain ⟨a,b⟩ := integral_bounds hw hd ht h hm
  constructor
  · apply le_trans _ a
    rw [← vacuum,partition,div_eq_mul_inv,prod_inv_distrib,inv_inv,← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hw i).le))))
      (fun i _ => by simpa only [neg_mul] using (join_bounds (t*w i)).1)
  · apply b.trans_eq
    rw [← vacuum,partition,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simpa only [neg_mul] using (join_bounds (t*w i)).2

end KSVacuum.Oscillator.Mehler

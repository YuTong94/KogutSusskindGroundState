import KSVacuum.MehlerEnds

/-!
# Exact products over the transverse modes
-/

noncomputable section
open MeasureTheory Real Finset Filter
namespace KSVacuum.Oscillator.Mehler
variable {s t c u : ℝ}
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {δ : ℝ}

def productKernel (w : ι → ℝ) (δ t : ℝ) (x y : ι → ℝ) :=
  ∏ i, kernel (sinh (δ*w i)) (t*w i) (x i) (y i)

theorem positive (hw : ∀ i, 0 < w i) (hd : 0 < δ) (ht : 0 < t) (x y : ι → ℝ) :
    0 < productKernel w δ t x y :=
  prod_pos fun i _ => kernel_pos (sinh_pos_iff.mpr (mul_pos hd (hw i))) (mul_pos ht (hw i)) _ _

theorem measurable {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → ι → ℝ}
    (hx : Measurable x) (hy : Measurable y) (w : ι → ℝ) (δ t : ℝ) :
    Measurable fun a => productKernel w δ t (x a) (y a) := by
  apply Finset.measurable_fun_prod
  intro i _
  have a := (measurable_pi_apply i).comp hx
  have b := (measurable_pi_apply i).comp hy
  simp only [Function.comp_def] at a b
  unfold kernel cost
  fun_prop

theorem convolution (hw : ∀ i, 0 < w i) (hd : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    (x y : ι → ℝ) : (∫ z, productKernel w δ s x z * productKernel w δ t z y) =
      productKernel w δ (s+t) x y := by
  simp only [productKernel,← Finset.prod_mul_distrib]
  erw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (μ := fun _ => volume)
    (fun i z => kernel (sinh (δ*w i)) (s*w i) (x i) z *
      kernel (sinh (δ*w i)) (t*w i) z (y i))]
  apply prod_congr rfl
  intro i _
  rw [add_mul,compose (sinh_pos_iff.mpr (mul_pos hd (hw i)))
    (mul_pos hs (hw i)) (mul_pos ht (hw i))]

theorem ends (hw : ∀ i, 0 < w i) (hd : 0 < δ) (ht : 0 < t) {a : ℝ} (ha : a^2 = 1) :
    (∫ x, productKernel w δ t x (a • x)) = ∏ i, join (t*w i) a := by
  simp only [productKernel,Pi.smul_apply,smul_eq_mul]
  erw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (μ := fun _ => volume)
    (fun i x => kernel (sinh (δ*w i)) (t*w i) x (a*x))]
  exact prod_congr rfl fun i _ => close (sinh_pos_iff.mpr (mul_pos hd (hw i)))
    (mul_pos ht (hw i)) ha

theorem integrable_ends (hw : ∀ i, 0 < w i) (hd : 0 < δ) (ht : 0 < t)
    {a : ℝ} (ha : a^2 = 1) :
    Integrable (fun x => productKernel w δ t x (a • x)) := by
  by_contra h
  have e := ends hw hd ht ha
  rw [integral_undef h] at e
  exact (prod_pos (s := univ) fun i _ => join_pos (mul_pos ht (hw i)) ha).ne e

end KSVacuum.Oscillator.Mehler

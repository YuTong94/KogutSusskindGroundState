import KSVacuum.MehlerProduct

/-!
# The twisted return is between the returns for −I and I

This comparison holds for each twist before the integral over colour.
-/

noncomputable section
open MeasureTheory Real Finset Filter
namespace KSVacuum.Oscillator.Mehler
variable {s t c u : ℝ}
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {δ : ℝ}

def Preserves (w : ι → ℝ) (O : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (x : ι → ℝ), ∑ i, f (w i) * O x i ^ 2 = ∑ i, f (w i) * x i ^ 2

def action (w : ι → ℝ) (δ t : ℝ) (x y : ι → ℝ) :=
  ∑ i, cost (sinh (δ*w i)) (t*w i) (x i) (y i)

variable {O : (ι → ℝ) → ι → ℝ}

theorem same (h : Preserves w O) (δ t a : ℝ) (x : ι → ℝ) :
    action w δ t (O x) (a • O x) = action w δ t x (a • x) := by
  have k (v z : ℝ) : cost (sinh (δ*v)) (t*v) z (a*z) =
      (width (sinh (δ*v)) (t*v) * (cosh (t*v)*(1+a^2)-2*a)) * z^2 := by
    rw [cost]; ring
  simp only [action,Pi.smul_apply,smul_eq_mul,k]
  exact h (fun v => width (sinh (δ*v)) (t*v) * (cosh (t*v)*(1+a^2)-2*a)) x

theorem chord (hc : 0 < c) (ht : 0 < t) (x y : ℝ) :
    cost c t x x + cost c t y y ≤ 2*cost c t x y ∧
      2*cost c t x y ≤ cost c t x (-x) + cost c t y (-y) := by
  have k := (width_pos hc ht).le
  unfold cost
  constructor
  · linarith only [mul_nonneg k (sq_nonneg (x-y))]
  · linarith only [mul_nonneg k (sq_nonneg (x+y))]

theorem bounds (hw : ∀ i, 0 < w i) (hd : 0 < δ) (ht : 0 < t)
    (h : Preserves w O) (x : ι → ℝ) :
    action w δ t x x ≤ action w δ t x (O x) ∧
    action w δ t x (O x) ≤ action w δ t x (-x) := by
  have k i := chord (sinh_pos_iff.mpr (mul_pos hd (hw i))) (mul_pos ht (hw i)) (x i) (O x i)
  have a := sum_le_sum (s := univ) fun i _ => (k i).1
  have b := sum_le_sum (s := univ) fun i _ => (k i).2
  rw [sum_add_distrib,← mul_sum] at a
  rw [sum_add_distrib,← mul_sum] at b
  have u := same h δ t 1 x
  have v := same h δ t (-1) x
  simp only [one_smul,neg_one_smul,action,Pi.neg_apply] at u v ⊢
  constructor <;> linarith only [a,b,u,v]

theorem product_eq (w : ι → ℝ) (δ t : ℝ) (x y : ι → ℝ) :
    productKernel w δ t x y =
      (∏ i, √(width (sinh (δ*w i)) (t*w i) / π)) * exp (-action w δ t x y) := by
  simp only [productKernel,kernel,Finset.prod_mul_distrib,← exp_sum,sum_neg_distrib,action]

theorem sandwich (hw : ∀ i, 0 < w i) (hd : 0 < δ) (ht : 0 < t)
    (h : Preserves w O) (x : ι → ℝ) :
    productKernel w δ t x (-x) ≤ productKernel w δ t x (O x) ∧
    productKernel w δ t x (O x) ≤ productKernel w δ t x x := by
  obtain ⟨u,v⟩ := bounds hw hd ht h x
  rw [product_eq,product_eq,product_eq]
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg v)) (by positivity),
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg u)) (by positivity)⟩

end KSVacuum.Oscillator.Mehler

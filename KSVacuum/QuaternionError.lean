import KSVacuum.Derivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A uniform first-order error calculus for quaternion words

The scale ε controls the size of the linear term. We propagate an ε²
remainder through products, reversals, averages and the radial map. The
estimates also cover the fallback branch.
-/

noncomputable section
open scoped Quaternion
open NormedSpace Set
namespace KSVacuum

theorem angular_exp_norm {a : ℍ} (h : a.re = 0) (t : ℝ) : ‖exp (t • a)‖ = 1 := by
  simp [Quaternion.norm_exp, h]

theorem angular_exp_dist {a : ℍ} (h : a.re = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • a) - 1‖ ≤ ‖a‖ * t := by
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := t) (C := ‖a‖) (f' := fun s => exp (s • a) * a)
    (fun s _ => (hasDerivAt_exp_smul_const a s).hasDerivWithinAt)
    (fun s _ => by rw [norm_mul, angular_exp_norm h, one_mul]) t ⟨ht, le_rfl⟩
  simpa using e

theorem angular_exp_error {a : ℍ} (h : a.re = 0) :
    ‖exp a - 1 - a‖ ≤ ‖a‖^2 := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => exp (t • a) - t • a)
      ((exp (s • a) - 1) * a) s := by
    rw [sub_mul, one_mul]
    simpa only [one_smul] using (hasDerivAt_exp_smul_const a s).fun_sub
      ((hasDerivAt_id' s).smul_const a)
  have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖(exp (s • a) - 1) * a‖ ≤ ‖a‖^2 := by
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_right
      ((angular_exp_dist h hs.1).trans (mul_le_of_le_one_right (norm_nonneg _) hs.2.le))
      (norm_nonneg _)
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt) hb 1 ⟨zero_le_one, le_rfl⟩
  simpa [sub_right_comm (exp a) 1 a] using e

structure Approx (q a : ℍ) (ε : ℝ) : Prop where
  ball : ‖q‖ ≤ 1
  skew : star a = -a
  size : ‖a‖ ≤ ε
  error : ‖q - 1 - a‖ ≤ ε^2

namespace Approx
variable {q p a b : ℍ} {ε δ : ℝ}

theorem one : Approx 1 0 0 := ⟨by simp, by simp, by simp, by simp⟩

theorem exponential (h : a.re = 0) : Approx (exp a) a ‖a‖ := by
  exact ⟨by simpa using (angular_exp_norm h 1).le, Quaternion.star_eq_neg.mpr h, le_rfl,
    angular_exp_error h⟩

theorem nonneg (h : Approx q a ε) : 0 ≤ ε := (norm_nonneg _).trans h.size

theorem mono (h : Approx q a ε) (he : ε ≤ δ) : Approx q a δ :=
  ⟨h.ball, h.skew, h.size.trans he, h.error.trans (pow_le_pow_left₀ h.nonneg he 2)⟩

theorem dist (h : Approx q a ε) : ‖q-1‖ ≤ 2 * ε := by
  rcases le_total ε 1 with h1 | h1
  · have e := norm_sub_norm_le (q-1) a
    nlinarith [h.error, h.size, h.nonneg]
  · linarith [norm_sub_le q 1, h.ball, norm_one (α := ℍ)]

theorem reverse (h : Approx q a ε) : Approx (star q) (-a) ε := by
  refine ⟨by rw [Quaternion.norm_star]; exact h.ball, by rw [star_neg, h.skew],
    by rw [norm_neg]; exact h.size, ?_⟩
  have e := Quaternion.norm_star (q-1-a)
  rw [star_sub, star_sub, star_one, h.skew] at e
  exact e.le.trans h.error

theorem mul (h : Approx q a ε) (k : Approx p b δ) :
    Approx (q*p) (a+b) (ε+δ) := by
  refine ⟨?_, by rw [star_add, h.skew, k.skew, neg_add],
    (norm_add_le _ _).trans (add_le_add h.size k.size), ?_⟩
  · rw [norm_mul]
    simpa using mul_le_mul h.ball k.ball (norm_nonneg _) zero_le_one
  have e : q*p - 1 - (a+b) = q*(p-1-b) + (q-1-a) + (q-1)*b := by
    rw [mul_sub, mul_sub, mul_one, sub_mul, one_mul]
    abel
  rw [e]
  have h1 : ‖q*(p-1-b)‖ ≤ δ^2 := by
    rw [norm_mul]
    simpa using mul_le_mul h.ball k.error (norm_nonneg _) zero_le_one
  have h2 : ‖(q-1)*b‖ ≤ (2*ε)*δ := by
    rw [norm_mul]
    exact mul_le_mul h.dist k.size (norm_nonneg _) ((norm_nonneg _).trans h.dist)
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h.error)) h2 |>.trans (le_of_eq (by ring)))

theorem average {ι : Type*} [Fintype ι] [Nonempty ι] {Q A : ι → ℍ}
    (h : ∀ i, Approx (Q i) (A i) ε) : Approx (avg Q) (avg A) ε := by
  refine ⟨norm_avg_le _ _ (fun i => (h i).ball), ?_,
    norm_avg_le _ _ (fun i => (h i).size), ?_⟩
  · simp only [avg, Quaternion.star_smul, star_sum, (h _).skew, Finset.sum_neg_distrib, smul_neg]
  · have sub_avg (f g : ι → ℍ) :
        avg (fun i => f i - g i) = avg f - avg g := by
      rw [avg, Finset.sum_sub_distrib, smul_sub, avg, avg]
    have e := norm_avg_le (fun i => Q i - 1 - A i) (ε^2) (fun i => (h i).error)
    rw [sub_avg, sub_avg, avg_const] at e
    exact e

theorem radius (h : Approx q a ε) : 1 - ‖q‖ ≤ ε^2 := by
  have h1 : 1 ≤ ‖1+a‖^2 := by
    rw [norm_add_sq_real, norm_one, Quaternion.inner_def, one_mul,
      Quaternion.re_star, Quaternion.star_eq_neg.mp h.skew]
    nlinarith [sq_nonneg ‖a‖]
  have h2 : 1 ≤ ‖1+a‖ := by nlinarith [norm_nonneg (1+a)]
  have h3 := norm_sub_norm_le (1+a) q
  rw [norm_sub_rev, ← sub_sub] at h3
  linarith [h.error]

theorem normalize (h : Approx q a ε) (p : Profile) (s : ℍ) (hs : ‖s‖ ≤ 1) :
    Approx (p.normalize q s) a (3*ε) := by
  have hb := p.normalize_ball q s hs
  refine ⟨hb, h.skew, h.size.trans (by linarith [h.nonneg]), ?_⟩
  have hd : ‖p.normalize q s - q‖ ≤ 5 * ε^2 := by
    rcases le_or_gt (3/5 : ℝ) ‖q‖ with he | he
    · have hp : 0 < ‖q‖ := by linarith
      have hr : 0 ≤ ‖q‖⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hp |>.mpr h.ball)
      rw [p.normalize_high _ _ he, show ‖q‖⁻¹ • q - q = (‖q‖⁻¹ - 1) • q by rw [sub_smul, one_smul],
        norm_smul_of_nonneg hr, sub_mul,
        inv_mul_cancel₀ hp.ne', one_mul]
      linarith [h.radius, sq_nonneg ε]
    · linarith [norm_sub_le (p.normalize q s) q, h.radius, h.ball]
  rw [show p.normalize q s - 1 - a = p.normalize q s - q + (q-1-a) by abel]
  exact (norm_add_le _ _).trans (by nlinarith [h.error, sq_nonneg ε])

theorem squared_error (h : Approx q a ε) :
    |‖q-1‖^2 - ‖a‖^2| ≤ 3*ε^3 := by
  rw [sq_sub_sq, abs_mul]
  have hd := (abs_norm_sub_norm_le (q-1) a).trans h.error
  have hs : |‖q-1‖+‖a‖| ≤ 3*ε := by
    rw [abs_of_nonneg (by positivity)]
    linarith [h.dist, h.size]
  calc
    _ ≤ (3*ε)*ε^2 := mul_le_mul hs hd (abs_nonneg _) (by linarith [h.nonneg])
    _ = _ := by ring

end Approx
end KSVacuum

import KSVacuum.HopfCube

/-!
# Uniform chord diameter for polar boxes
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Real
variable {r x y z s : ℝ}

theorem root_difference (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x-y| ≤ r^2) :
    |√x-√y| ≤ r := by
  have k {a b : ℝ} (hb : 0 ≤ b) (hab : a-b ≤ r^2) : √a-√b ≤ r := by
    rw [sub_le_iff_le_add,sqrt_le_iff]
    exact ⟨by positivity,by nlinarith only [hab,sq_sqrt hb,mul_nonneg hr (sqrt_nonneg b)]⟩
  exact abs_sub_le_iff.mpr ⟨k hy (abs_le.mp h).2,k hx (by linarith only [(abs_le.mp h).1])⟩

theorem scaled (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (h : |x-y| ≤ r^2) (l : |z-s| ≤ r^2)
    (f : ℝ → ℝ) (u : ∀ t, |f t| ≤ 1) (v : ∀ t w, |f t-f w| ≤ |t-w|) :
    |√x * f (2*π*z) - √y * f (2*π*s)| ≤ 9*r := by
  have b : |f (2*π*z)-f (2*π*s)| ≤ 8*r := by
    apply (v _ _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
    exact mul_le_mul (by linarith only [pi_le_four]) (l.trans (pow_le_of_le_one hr hr' (by decide)))
      (abs_nonneg _) (by norm_num)
  have k := mul_le_mul (root_difference hr hx hy h) (u (2*π*z)) (abs_nonneg _) hr
  have m := mul_le_mul (sqrt_le_one.mpr hy') b (abs_nonneg _) zero_le_one
  rw [← abs_mul,mul_one] at k
  rw [← abs_of_nonneg (sqrt_nonneg y),← abs_mul,one_mul] at m
  rw [show √x * f (2*π*z) - √y * f (2*π*s) =
    (√x-√y)*f (2*π*z) + √y*(f (2*π*z)-f (2*π*s)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add k m).trans_eq (by ring))

theorem box_chord (hr : 0 ≤ r) (hr' : r ≤ 1) {p q : Box} (h : dist p q ≤ r^2) :
    ‖reprQ (coords p) - reprQ (coords q)‖ ≤ 18*r := by
  simp only [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,max_le_iff] at h
  have l := scaled hr hr' p.1.2.1 q.1.2.1 q.1.2.2 h.1 h.2.1
  have b : |(1-(p.1:ℝ))-(1-(q.1:ℝ))| ≤ r^2 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h.1
  have m := scaled hr hr' (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr q.1.2.2)
    (sub_le_self _ q.1.2.1) b h.2.2
  have k {x : ℝ} (e : |x| ≤ 9*r) : x^2 ≤ (9*r)^2 := sq_le_sq.mpr (e.trans (le_abs_self _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_components]
  have e := add_le_add (add_le_add (add_le_add (k (l cos abs_cos_le_one abs_cos_sub_cos_le))
    (k (l sin abs_sin_le_one abs_sin_sub_sin_le))) (k (m cos abs_cos_le_one abs_cos_sub_cos_le)))
    (k (m sin abs_sin_le_one abs_sin_sub_sin_le))
  exact e.trans_eq (by ring)

end KSVacuum.Quadrature.Hopf

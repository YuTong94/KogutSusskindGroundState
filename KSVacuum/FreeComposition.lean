import KSVacuum.GaussianInsertions

/-!
# Exact gluing between retained layers, including the six flat modes
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

open Haar MeasureTheory
variable {t : ℝ} {n : ℕ}
variable {s w : ℝ}

theorem free_particle (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ z : ℝ, particle s x z * particle t z y) = particle (s+t) x y := by
  let c := (s+t)/(2*s*t)
  let m := (t*x+s*y)/(s+t)
  have h (z : ℝ) : particle s x z * particle t z y =
      √(1/(2*π*s)) * √(1/(2*π*t)) * exp (-((x-y)^2/(2*(s+t)))) * exp (-c*(z-m)^2) := by
    rw [particle,particle,mul_mul_mul_comm,mul_assoc (√_ * √_),← exp_add,← exp_add]
    congr 2
    unfold c m
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul,integral_sub_right_eq_self (fun z : ℝ => exp (-c*z^2)),
    integral_gaussian,mul_right_comm,particle]
  congr 1
  rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
  congr 1
  unfold c
  field_simp

theorem kernel_compose (hw : 0 ≤ w) (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ z : ℝ, oscillator w s x z * oscillator w t z y) = oscillator w (s+t) x y := by
  rcases hw.eq_or_lt with h|h
  · simpa only [← h,oscillator,ite_true] using free_particle hs ht x y
  · simp only [oscillator,ite_eq_right h.ne',add_mul]
    exact Mehler.compose h (mul_pos hs h) (mul_pos ht h) _ _

theorem free_positive (hd : 0 < δ) (x y : Vector N) : 0 < transfer hn r δ 0 x y := by
  have a := radius_pos hn r hd
  unfold transfer amplitude
  exact mul_pos (prod_pos (fun i _ => div_pos (by positivity) (a i))) (exp_pos _)

theorem free_compose (hs : 0 < s) (ht : 0 < t) (x y : Vector N) :
    (∫ z, transfer hn r s 0 x z * transfer hn r t 0 z y) = transfer hn r (s+t) 0 x y := by
  simp only [← product_free hn r hs,← product_free hn r ht,← product_free hn r (add_pos hs ht),
    ← prod_mul_distrib]
  erw [integral_fintype_prod_eq_prod (E := fun _ : Index N => ℝ) (μ := fun _ => volume)
    (fun i z => oscillator (freq hn r 0 i) s (x i) z * oscillator (freq hn r 0 i) t z (y i))]
  exact prod_congr rfl fun i _ => kernel_compose (freq_nonneg hn r 0 i) hs ht _ _

end KSVacuum.Oscillator.Mesh

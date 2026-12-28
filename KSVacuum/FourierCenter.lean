import KSVacuum.FourierPrice

/-!
# The zero Fourier coefficient on two circles with arbitrary twists
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
open Measurement.Fourier

def mean (T : ℕ) (s : ℝ) (f : ℝ → ℂ) := (T:ℂ)⁻¹ * ∑ i : Fin T, f (angle s i)

theorem mean_eq (h : 0 < T) (s : ℝ) (f : ℝ → ℂ) :
    mean T s f = coefficient s (⟨0,h⟩ : Fin T) f := by
  simp [mean,coefficient,phaseAt,turn_zero]

theorem mean_const (h : 0 < T) (s : ℝ) (z : ℂ) : mean T s (fun _ => z) = z := by
  rw [mean_eq h,time_zero]

theorem mean_diff (h : 0 < T) (s : ℝ) (q : ∀ t, ‖f t - g t‖ ≤ b) :
    ‖mean T s f - mean T s g‖ ≤ b := by
  rw [mean_eq h,mean_eq h]
  exact coefficient_estimate _ _ _ _ _ q

theorem mean_le (h : 0 < T) (s : ℝ) (q : ∀ t, ‖f t‖ ≤ b) : ‖mean T s f‖ ≤ b := by
  simpa [mean_const h] using
    mean_diff (f:=f) (g:=fun _ => 0) (b:=b) h s (by simpa using q)

theorem mean_add (T : ℕ) (s : ℝ) (f g : ℝ → ℂ) :
    mean T s (fun t => f t + g t) = mean T s f + mean T s g := by
  simp [mean,sum_add_distrib,mul_add]

theorem mean_limit (T : ℕ) (s : ℝ) {F : ℕ → ℝ → ℂ}
    (h : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => mean T s (F n)) atTop (𝓝 (mean T s f)) :=
  tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => h (angle s i))

theorem Weighted.center (w : Weighted α b f) (a : 0 ≤ α)
    (h : 0 < T) (q : 0 < U) (s t : ℝ) :
    ‖mean T s f - mean U t f‖ ≤ 2*exp (-α * (min T U:ℕ))*b := by
  induction w with
  | term j z =>
    by_cases v : j.natAbs < min T U
    · have k : Band j.natAbs (fun r => character j r * z) := Band.term j (by omega) (by omega) z
      rw [mean_eq h,mean_eq q,k.same_center h q (by omega) (by omega) s t,sub_self,norm_zero]
      positivity
    have e (r : ℝ) : ‖character j r * z‖ ≤ ‖z‖ := by rw [norm_mul,character,wave_norm,one_mul]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (mean_le h s e) (mean_le q t e)).trans
    have u : (↑(min T U):ℝ) ≤ |(j:ℝ)| := by
      rw [← Int.cast_abs]
      have g : ((min T U:ℕ):ℤ) ≤ (j.natAbs:ℤ) := by exact_mod_cast (le_of_not_gt v)
      rw [Int.natCast_natAbs] at g
      exact_mod_cast g
    have w : 1 ≤ exp (-α*(min T U:ℕ)) * exp (α*|(j:ℝ)|) := by
      rw [← exp_add,one_le_exp_iff]
      nlinarith
    linarith [mul_le_mul_of_nonneg_right w (norm_nonneg z)]
  | add _ _ x y =>
    rw [mean_add,mean_add,add_sub_add_comm,mul_add]
    exact (norm_add_le _ _).trans (add_le_add x y)
  | mono _ e x => exact x.trans (mul_le_mul_of_nonneg_left e (by positivity))
  | limit _ l ih =>
    exact le_of_tendsto ((mean_limit _ _ l).sub (mean_limit _ _ l)).norm (Eventually.of_forall ih)

end KSVacuum.CircleLog

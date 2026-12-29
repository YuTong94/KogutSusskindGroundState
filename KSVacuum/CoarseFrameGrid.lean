import KSVacuum.RectFillMetric
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Separated sets of quaternions with a prescribed small norm
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

abbrev Code (m : ℕ) := Fin 4 → Fin m

def frameAxis : ℍ ≃L[ℝ] (Fin 4 → ℝ) :=
  (QuaternionAlgebra.linearEquivTuple (-1:ℝ) 0 (-1)).toContinuousLinearEquiv

def scale₄ := 1 + ‖frameAxis.toContinuousLinearMap‖ + ‖frameAxis.symm.toContinuousLinearMap‖

theorem scale₄_pos : 0 < scale₄ := by unfold scale₄; positivity

variable {m : ℕ} {t : ℝ}

def digits (t : ℝ) (a : Code m) : Fin 4 → ℝ := fun j => (a j:ℕ)*t

def perturbation (t : ℝ) (a : Code m) := frameAxis.symm (digits t a)

theorem perturbation_size (h : 0 < t) (a : Code m) :
    ‖perturbation t a‖ ≤ scale₄ * (m*t) := by
  refine (frameAxis.symm.toContinuousLinearMap.le_opNorm (digits t a)).trans
    (mul_le_mul ?_ ?_ (norm_nonneg _) scale₄_pos.le)
  · exact le_add_of_nonneg_left (by positivity)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [digits,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (a i).isLt.le) h.le

theorem digits_apart (h : 0 < t) (a b : Fin m) (e : a ≠ b) :
    t ≤ |(a:ℕ)*t - (b:ℕ)*t| := by
  rcases lt_or_gt_of_ne e with g|g
  · have d : (a:ℝ)+1 ≤ b := by exact_mod_cast (show (a:ℕ)+1 ≤ b from g)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right d h.le]) (neg_le_abs _)
  have d : (b:ℝ)+1 ≤ a := by exact_mod_cast (show (b:ℕ)+1 ≤ a from g)
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right d h.le]) (le_abs_self _)

theorem perturbation_apart (h : 0 < t) {a b : Code m} (e : a ≠ b) :
    t ≤ scale₄ * ‖perturbation t a - perturbation t b‖ := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp e
  have u := frameAxis.toContinuousLinearMap.le_opNorm (perturbation t a - perturbation t b)
  refine le_trans ?_ (u.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  · change _ ≤ ‖frameAxis (frameAxis.symm _ - frameAxis.symm _)‖
    rw [map_sub,frameAxis.apply_symm_apply,frameAxis.apply_symm_apply]
    refine le_trans ?_ (norm_le_pi_norm _ j)
    rw [Real.norm_eq_abs]
    exact digits_apart h _ _ hj
  unfold scale₄
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (norm_nonneg frameAxis.symm.toContinuousLinearMap))

end KSVacuum.Haar.Forest.Rect.CoarseFrame

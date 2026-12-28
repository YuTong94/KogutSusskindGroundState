import KSVacuum.HeatTrace
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The first two variational levels, with multiplicity

The inner product spaces can be form domains and need not be complete.
This version covers both an infinite operator and a finite compression.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum

structure TwoLevels (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : ℝ) where
  form : H → ℝ
  ground : H
  excited : H
  unit : ‖ground‖ = 1
  second : ‖excited‖ = 1
  orth : ⟪ground,excited⟫_ℂ = 0
  ordered : a ≤ b
  plane : ∀ c d : ℂ, form (c • ground + d • excited) = a * ‖c‖^2 + b * ‖d‖^2
  spectral : ∀ v, a * ‖v‖^2 + (b-a)*(‖v‖^2 - ‖⟪ground,v⟫_ℂ‖^2) ≤ form v

namespace TwoLevels
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {a b r s : ℝ} (h : TwoLevels H a b)

theorem ground_energy : h.form h.ground = a := by simpa using h.plane 1 0

theorem excited_energy : h.form h.excited = b := by simpa using h.plane 0 1

theorem overlap (v : H) : ‖⟪h.ground,v⟫_ℂ‖ ≤ ‖v‖ := by
  simpa [h.unit] using norm_inner_le_norm h.ground v

theorem first (v : H) : a * ‖v‖^2 ≤ h.form v := by
  have e := pow_le_pow_left₀ (norm_nonneg _) (h.overlap v) 2
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.ordered)
    (sub_nonneg.mpr e))) (h.spectral v)

theorem higher {v : H} (hv : ⟪h.ground,v⟫_ℂ = 0) : b * ‖v‖^2 ≤ h.form v := by
  have e := h.spectral v
  rw [hv,norm_zero] at e
  linarith

theorem norm_plane (c d : ℂ) : ‖c • h.ground + d • h.excited‖^2 = ‖c‖^2 + ‖d‖^2 := by
  have e : ⟪c • h.ground,d • h.excited⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_smul_right,h.orth,mul_zero,mul_zero]
  rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e]
  simp [norm_smul,h.unit,h.second,sq]

/-- A nonzero trial vector with the upper energy bound, annihilated by
one prescribed linear functional. This also works with degenerate levels. -/
theorem trial (T : H →ₗ[ℂ] F) (w : F) :
    ∃ v, 0 < ‖v‖^2 ∧ h.form v ≤ b * ‖v‖^2 ∧ ⟪w,T v⟫_ℂ = 0 := by
  let d := ⟪w,T h.ground⟫_ℂ
  let c := ⟪w,T h.excited⟫_ℂ
  by_cases hd : d = 0
  · exact ⟨h.ground,by rw [h.unit]; norm_num,by simpa [h.unit,h.ground_energy] using h.ordered,hd⟩
  refine ⟨c • h.ground + (-d) • h.excited, ?_, ?_, ?_⟩
  · rw [h.norm_plane,norm_neg]
    have := norm_pos_iff.mpr hd
    positivity
  · rw [h.plane,h.norm_plane,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h.ordered (sq_nonneg _)) le_rfl
  · rw [map_add,map_smul,map_smul,inner_add_right,inner_smul_right,inner_smul_right]
    change c*d + -d*c = 0
    ring

end TwoLevels
end KSVacuum

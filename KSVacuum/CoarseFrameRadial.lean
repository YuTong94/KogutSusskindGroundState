import KSVacuum.CoarseFrameControl

/-!
# Normalizing a quaternionic section preserves the inverse-width estimate
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

variable {N M T D : ℕ} {U : Edge N M T → GroupQ} {f : Vert N M T → ℍ}
  {σ L : ℝ}

theorem radial_identity (q : ℍ) : ‖q‖ • reprQ (normalize q 1) = q := by
  by_cases h : q = 0
  · simp [h]
  have a := norm_ne_zero_iff.mpr h
  rw [normalize_repr,ite_eq_right a,smul_inv_smul₀ a]

theorem radial_change (q : ℍ) (s : ℝ) :
    ‖q - s • reprQ (normalize q 1)‖ = |‖q‖-s| := by
  have a := congrArg (fun p => ‖p - s • reprQ (normalize q 1)‖) (radial_identity q)
  rw [← a,← sub_smul,norm_smul,Real.norm_eq_abs,repr_unit,mul_one]

theorem radial_step (q v : ℍ) (u : GroupQ) :
    ‖q‖ * dist (normalize q 1 * u) (normalize v 1) ≤ 2*‖q * reprQ u-v‖ := by
  rw [dist_repr,map_mul,← Real.norm_of_nonneg (norm_nonneg q),← norm_smul,
    smul_sub,← smul_mul_assoc,radial_identity]
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_
  rw [radial_change,abs_sub_comm,two_mul]
  have h := abs_norm_sub_norm_le (q * reprQ u) v
  rw [norm_mul,repr_unit,mul_one] at h
  exact add_le_add le_rfl h

theorem Control.normalize (b : Control U D L f) (p : 0 < σ) (h : ∀ y, σ ≤ ‖f y‖) :
    ∃ g : Vert N M T → GroupQ, ∀ e, dist (changeFrame U g e) 1 ≤ (2*L/σ)/D := by
  refine ⟨fun y => (Rect.normalize (f y) 1)⁻¹,fun e => ?_⟩
  rw [changeFrame,inv_inv,end_dist,div_right_comm,le_div_iff₀ p,mul_comm]
  refine (mul_le_mul_of_nonneg_right (h _) dist_nonneg).trans
    ((radial_step ..).trans ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (b e) zero_le_two

end KSVacuum.Haar.Forest.Rect.CoarseFrame

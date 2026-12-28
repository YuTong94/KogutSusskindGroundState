import KSVacuum.TwoLevels

/-!
# Variational transfer with a penalized complement

A linear map into a second form domain retains part of the norm.
An energy floor on the discarded part replaces a separate estimate of
its mass. This permits the same argument for cutoffs and projections.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {a b r s k D ε : ℝ} {h : TwoLevels H a b} {f : TwoLevels F r s}

structure FormTransfer (h : TwoLevels H a b) (f : TwoLevels F r s) (k D ε : ℝ) where
  map : H →ₗ[ℂ] F
  contraction : ∀ v, ‖map v‖^2 ≤ ‖v‖^2
  bound : ∀ v, k * f.form (map v) + D * (‖v‖^2 - ‖map v‖^2) ≤ h.form v + ε * ‖v‖^2

namespace FormTransfer
variable (t : FormTransfer h f k D ε)

theorem split {A B m n q : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (hle : n ≤ m)
    (he : A * n + B * (m-n) ≤ q * m) : min A B ≤ q := by
  apply le_of_mul_le_mul_right _ hm
  calc
    _ = min A B * n + min A B * (m-n) := by ring
    _ ≤ A * n + B * (m-n) :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hn)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hle))
    _ ≤ _ := he

theorem first_trial : k * f.form (t.map h.ground) + D * (1 - ‖t.map h.ground‖^2) ≤ a + ε := by
  simpa only [h.unit,h.ground_energy,one_pow,mul_one] using t.bound h.ground

theorem retained (hD : a + ε < D) :
    k * f.form (t.map h.ground) ≤ (a+ε) * ‖t.map h.ground‖^2 := by
  have e := t.contraction h.ground
  rw [h.unit,one_pow] at e
  linarith [mul_le_mul_of_nonneg_right hD.le (sub_nonneg.mpr e),t.first_trial]

theorem nonzero (hk : 0 ≤ k) (hD : a + ε < D) : t.map h.ground ≠ 0 := by
  have e := mul_le_mul_of_nonneg_left (f.first (t.map h.ground)) hk
  have u := t.first_trial
  intro hz
  rw [hz,norm_zero] at e u
  linarith

include t

theorem first (hk : 0 ≤ k) : min (k*r) D ≤ a + ε := by
  refine split (by norm_num : (0:ℝ) < 1) (sq_nonneg ‖t.map h.ground‖) ?_ ?_
  · simpa [h.unit] using t.contraction h.ground
  · rw [mul_one,mul_assoc]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (f.first _) hk) le_rfl) t.first_trial

theorem second (hk : 0 ≤ k) : min (k*s) D ≤ b + ε := by
  obtain ⟨v,hv,hb,ho⟩ := h.trial t.map f.ground
  apply split hv (sq_nonneg _) (t.contraction v)
  rw [add_mul,mul_assoc]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (f.higher ho) hk) le_rfl)
    (le_trans (t.bound _) (add_le_add hb le_rfl))

theorem levels (hk : 0 ≤ k) (hD : b + ε < D) : k*r ≤ a+ε ∧ k*s ≤ b+ε :=
  ⟨(min_le_iff.mp (t.first hk)).resolve_right (not_le.mpr (lt_of_le_of_lt
      (add_le_add h.ordered le_rfl) hD)),
    (min_le_iff.mp (t.second hk)).resolve_right (not_le.mpr hD)⟩

theorem lower (hk : 0 ≤ k) (hD : k*s ≤ D) : k*r ≤ a+ε ∧ k*s ≤ b+ε := by
  have h₁ := t.first hk
  have h₂ := t.second hk
  rw [min_eq_left ((mul_le_mul_of_nonneg_left f.ordered hk).trans hD)] at h₁
  rw [min_eq_left hD] at h₂
  exact ⟨h₁,h₂⟩

end FormTransfer
end KSVacuum

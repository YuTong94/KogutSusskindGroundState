import KSVacuum.TwoLevels
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Recovering the variational data from spectral expansions

Only the norm and energy identities are used, so the eigenvectors may
live in the form domain with the ambient Hilbert norm.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type*} {g e : ι} {level : ι → ℝ} {Q : H → ℝ}

structure SpectralForm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H → ℝ) (level : ι → ℝ) where
  v : ι → H
  orth : Orthonormal ℂ v
  norm : ∀ u, HasSum (fun i => ‖⟪v i,u⟫_ℂ‖^2) (‖u‖^2)
  energy : ∀ u, HasSum (fun i => level i * ‖⟪v i,u⟫_ℂ‖^2) (Q u)

namespace SpectralForm
variable (h : SpectralForm H Q level)

theorem plane (hne : g ≠ e) (c d : ℂ) :
    Q (c • h.v g + d • h.v e) = level g * ‖c‖^2 + level e * ‖d‖^2 := by
  classical
  apply (h.energy _).unique
  apply ((hasSum_ite_eq g (level g * ‖c‖^2)).add
    (hasSum_ite_eq e (level e * ‖d‖^2))).congr_fun
  intro i
  by_cases h₁ : i = g
  · subst i
    simp [inner_add_right,inner_smul_right,h.orth.inner_eq_zero hne,
      inner_self_eq_norm_sq_to_K,h.orth.norm_eq_one,hne]
  by_cases h₂ : i = e
  · subst i
    simp [inner_add_right,inner_smul_right,h.orth.inner_eq_zero h₁,
      inner_self_eq_norm_sq_to_K,h.orth.norm_eq_one,h₁]
  simp [inner_add_right,inner_smul_right,h.orth.inner_eq_zero h₁,h.orth.inner_eq_zero h₂,h₁,h₂]

theorem lower (h₂ : ∀ i, i ≠ g → level e ≤ level i) (u : H) :
    level g * ‖u‖^2 + (level e - level g)*(‖u‖^2 - ‖⟪h.v g,u⟫_ℂ‖^2) ≤ Q u := by
  classical
  refine hasSum_le ?_ (((h.norm u).mul_left _).add
    (((h.norm u).sub (hasSum_ite_eq g _)).mul_left _)) (h.energy u)
  intro i
  by_cases hi : i = g
  · simp [hi]
  simp only [ite_eq_right hi,sub_zero]
  linarith [mul_le_mul_of_nonneg_right (h₂ i hi) (sq_nonneg ‖⟪h.v i,u⟫_ℂ‖)]

def levels (hne : g ≠ e) (h₁ : level g ≤ level e) (h₂ : ∀ i, i ≠ g → level e ≤ level i) :
    TwoLevels H (level g) (level e) where
  form := Q
  ground := h.v g
  excited := h.v e
  unit := h.orth.norm_eq_one _
  second := h.orth.norm_eq_one _
  orth := h.orth.inner_eq_zero hne
  ordered := h₁
  plane := h.plane hne
  spectral := h.lower h₂

def discrete {S : HeatSpectrum} (d : SpectralForm H Q S.level) :
    TwoLevels H (S.level 0) (S.level 1) :=
  d.levels zero_ne_one (S.ordered (by decide)) (fun i hi => S.ordered (Nat.one_le_iff_ne_zero.mpr hi))

end SpectralForm
end KSVacuum

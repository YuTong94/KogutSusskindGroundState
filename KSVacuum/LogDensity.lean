import KSVacuum.LogNormalize

/-!
# The determinant density per temporal cell on a twisted ring
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : ℝ → Matrix I I ℂ} {A : Matrix I I ℂ}
open Matrix
variable {H : ℤ → Square I}

structure Fiber (α M a b : ℝ) (H : ℤ → Square I) : Prop where
  decay : 0 < α
  localize : Localized α M H
  gap : 0 < a
  bounds : a ≤ b
  symmetry : ∀ t, (symbol H t).IsHermitian
  window : ∀ t i, a ≤ (symmetry t).eigenvalues i ∧ (symmetry t).eigenvalues i ≤ b

def budget (M b : ℝ) := max 2 (1 + |b⁻¹| * M)

def density (H : ℤ → Square I) (T : ℕ) (s : ℝ) :=
  log ‖(twisted T s H).det‖ / T

namespace Fiber
variable (h : Fiber α M a b H)
include h

theorem regular : Regular (normalize b ∘ symbol H) α (budget M b) (1-a/b) := by
  have b₀ := h.gap.trans_le h.bounds
  have r := (h.localize.bound h.decay.le).normalize_bound h.decay.le b
  obtain ⟨w,e,l⟩ := r
  exact ⟨h.decay,le_max_left _ _,⟨w,e,fun i => (l i).trans (le_max_right _ _)⟩,
    fun t => normalize_herm (h.symmetry t) b,
    fun t => normalize_eigenvalues (h.symmetry t) b₀ (h.window t),
    sub_nonneg.mpr ((div_le_one b₀).mpr h.bounds),sub_lt_self _ (div_pos h.gap b₀)⟩

theorem nonsing (t : ℝ) : (symbol H t).det ≠ 0 := by
  rw [(h.symmetry t).det_eq_prod_eigenvalues]
  exact prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr
    (h.gap.trans_le (h.window t i).1).ne'

theorem nonzero (r : 0 < T) (s : ℝ) : (twisted T s H).det ≠ 0 := by
  rw [period_det r s h.decay.le h.localize]
  exact prod_ne_zero_iff.mpr fun _ _ => h.nonsing _

theorem normalized (t : ℝ) :
    ld (normalize b (symbol H t)) =
      (Fintype.card I:ℂ) * (log b:ℂ) - (log ‖(symbol H t).det‖:ℂ) := by
  have bp := h.gap.trans_le h.bounds
  have z : ‖(symbol H t).det‖ ≠ 0 := norm_ne_zero_iff.mpr (h.nonsing t)
  have q : b⁻¹ • symbol H t = ((b⁻¹:ℝ):ℂ) • symbol H t := by
    ext i j; simp [Complex.real_smul]
  rw [ld,normalize,sub_sub_cancel,q,det_smul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr bp),log_mul (by positivity) z,log_pow,log_inv]
  push_cast
  ring

theorem as_mean (r : 0 < T) (s : ℝ) :
    mean T s (ld ∘ (normalize b ∘ symbol H)) =
      (Fintype.card I:ℂ)*(log b:ℂ) - (density H T s:ℂ) := by
  have t : (T:ℂ) ≠ 0 := by exact_mod_cast r.ne'
  rw [density,period_det r s h.decay.le h.localize,norm_prod,log_prod
    (fun i _ => norm_ne_zero_iff.mpr (h.nonsing (angle s i)))]
  simp only [mean,Function.comp_apply,h.normalized,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp

end Fiber
end KSVacuum.CircleLog

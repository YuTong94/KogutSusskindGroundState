import KSVacuum.CellTensor

/-!
# Transported Gaussian with an arbitrary cutoff
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

open Physical.Tensor
variable {d : ℝ}

variable {T : Residual N →ₗ[ℝ] Residual N} {R l u δ : ℝ}
  (h : LinkBox d) (k : Range T l u)

structure Window (N : ℕ) (R : ℝ) where
  cut : Residual N → ℝ
  meas : Measurable cut
  bound : ∀ x, cut x ∈ Icc (0:ℝ) 1
  center : ∀ x, ‖x‖ ≤ 2*R → cut x = 1

namespace Window
variable (w : Window N R)

def profile (x : Residual N) := w.cut x * k.amplitude x

theorem profile_meas : Measurable (w.profile k) := w.meas.mul k.continuous.measurable

theorem profile_mem (x : Residual N) :
    w.profile k x ∈ Icc (0:ℝ) (k.amplitude x) :=
  ⟨mul_nonneg (w.bound x).1 (k.amplitude_pos x).le,
    mul_le_of_le_one_left (k.amplitude_pos x).le (w.bound x).2⟩

theorem energy_le (x : Residual N) :
    ‖(w.profile k x:ℂ)‖^2 ≤ k.amplitude x ^ 2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact pow_le_pow_left₀ (w.profile_mem k x).1 (w.profile_mem k x).2 _

theorem energy_int :
    Integrable (fun x => ‖(w.profile k x:ℂ)‖^2) := by
  apply k.square_integrable.mono' (by have := w.profile_meas k; fun_prop)
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact w.energy_le k x

def packet : Joint (Free N) := h.transport (Complex.continuous_ofReal.measurable.comp (w.profile_meas k)) (w.energy_int k).integrableOn

theorem packet_norm : ‖w.packet h k‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [packet,h.transport_norm,one_pow]
  refine (integral_mono (w.energy_int k).integrableOn.integrable k.square_integrable.integrableOn.integrable
    (w.energy_le k)).trans ?_
  rw [← k.mass (domain_meas d N)]
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

theorem packet_pair (hd : reach S < d) (p : Clean N S) :
    ⟪column (fun _ => h.cellMap hS hd) p,w.packet h k⟫_ℂ =
      ↑(width S N * ∫ x in region p, w.profile k x) := by
  rw [packet,h.column_pair,Complex.ofReal_mul,← integral_complex_ofReal]
  rfl

end Window
end KSVacuum.Atlas

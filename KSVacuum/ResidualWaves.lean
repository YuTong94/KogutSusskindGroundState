import KSVacuum.ResidualHaar

/-!
# Isometric transport from residual logarithms to the Haar register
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

variable {f g : Residual N → ℂ}

namespace LinkBox
variable (h : LinkBox d)

include h in
theorem wrapAll_inner (hf : Measurable f) (hg : Measurable g) :
    (∫ u, ⟪wrapAll d f u,wrapAll d g u⟫_ℂ ∂Haar.product probability (Free N)) =
      ∫ x in domain d N, ⟪f x,g x⟫_ℂ := by
  have e : (fun u => ⟪wrapAll d f u,wrapAll d g u⟫_ℂ) =
      (chart d N).indicator (fun u => ⟪localWave d f u,localWave d g u⟫_ℂ) := by
    ext u
    by_cases k : u ∈ chart d N <;> simp [wrapAll,k]
  have m : Measurable (fun u => ⟪localWave d f u,localWave d g u⟫_ℂ) :=
    (continuous_inner (𝕜 := ℂ)).measurable.comp
      ((localWave_meas d hf).prodMk (localWave_meas d hg))
  rw [e,integral_indicator chart_meas,← (h.array_law N).map_eq,
    integral_map (h.array_law N).measurable.aemeasurable m.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul residualJac_meas
      (ae_of_all _ fun x => lt_top_iff_ne_top.mpr (residualJac_ne x))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (domain_meas d N)] with x hx
  exact h.local_pair hx

include h in
theorem wrapAll_mem (hf : Measurable f)
    (hi : IntegrableOn (fun x => ‖f x‖^2) (domain d N)) :
    MemLp (wrapAll d f) 2 (Haar.product probability (Free N)) := by
  rw [wrapAll,memLp_indicator_iff_restrict chart_meas.nullMeasurableSet,
    memLp_two_iff_integrable_sq_norm (localWave_meas d hf).aestronglyMeasurable,
    ← (h.array_law N).map_eq,
    integrable_map_measure ((localWave_meas d hf).norm.pow_const 2).aestronglyMeasurable
      (h.array_law N).measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' residualJac_meas
      (ae_of_all _ fun x => lt_top_iff_ne_top.mpr (residualJac_ne x))]
  apply hi.congr
  filter_upwards [ae_restrict_mem (domain_meas d N)] with x hx
  simp only [Function.comp_apply,localWave,h.log_exp hx,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,smul_eq_mul,← mul_assoc,h.cancel hx,one_mul]

def transport (hf : Measurable f) (hi : IntegrableOn (fun x => ‖f x‖^2) (domain d N)) :
    Joint (Free N) := (h.wrapAll_mem hf hi).toLp _

theorem transport_ae (hf : Measurable f) (hi : IntegrableOn (fun x => ‖f x‖^2) (domain d N)) :
    ⇑(h.transport hf hi) =ᵐ[Haar.product probability (Free N)] wrapAll d f :=
  (h.wrapAll_mem hf hi).coeFn_toLp

theorem transport_norm (hf : Measurable f) (hi : IntegrableOn (fun x => ‖f x‖^2) (domain d N)) :
    ‖h.transport hf hi‖^2 = ∫ x in domain d N, ‖f x‖^2 := by
  have t : ⟪h.transport hf hi,h.transport hf hi⟫_ℂ =
      ∫ x in domain d N, ⟪f x,f x⟫_ℂ := by
    rw [L2.inner_def,← h.wrapAll_inner hf hf]
    apply integral_congr_ae
    filter_upwards [h.transport_ae hf hi] with u k
    rw [k]
  simp only [inner_self_eq_norm_sq_to_K] at t
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa using t

end LinkBox
end KSVacuum.Atlas

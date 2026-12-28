import KSVacuum.SlicePotential

/-!
# Transport of scalar energy densities to physical Haar space
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 155000
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

open Tensor

def scaled (d : ℝ) (F : Residual N → ℝ) (p : Free N → GroupQ) :=
  normalizeAt d p ^ 2 * F (logArray p)

def push (hn : 0 < N) (d : ℝ) (F : Residual N → ℝ) (V : Config N) :=
  (chart d N).indicator (scaled d F) (Haar.fix hn V)

variable {F : Residual N → ℝ} {U : Config N}

theorem scaled_meas (h : Measurable F) : Measurable (scaled d F) := by
  have q : Measurable (normalizeAt (N := N) d) :=
    Finset.measurable_prod _ fun i _ => (((haarJac_smooth d 0).continuous.measurable.comp
      continuous_angle.measurable).comp (measurable_pi_apply i)).sqrt.inv
  exact (q.pow_const _).mul (h.comp logArray_meas)

theorem push_eq (h : LinkBox d) (hu : U ∈ region hn d) (F : Residual N → ℝ) :
    push hn d F U = weight d (coord hn U) ^ 2 * F (coord hn U) := by
  rw [push,indicator_of_mem (show Haar.fix hn U ∈ chart d N from hu),
    weight_eq h (coord_domain hu),coord_recover hu]
  rfl

theorem scaled_cancel (h : LinkBox d) (hz : z ∈ Atlas.domain d N) :
    (residualJac d z).toReal • scaled d F (expArray z) = F z := by
  rw [scaled,smul_eq_mul,← mul_assoc,h.cancel hz,one_mul,h.log_exp hz]

theorem push_int (h : LinkBox d) (hf : Measurable F) (hi : Integrable F) :
    Integrable (push hn d F) (law N) := by
  have p := tree_law hn
  have q := h.array_law N
  apply p.integrable_comp_of_integrable (g := (chart d N).indicator (scaled d F))
  rw [integrable_indicator_iff chart_meas,IntegrableOn,← q.map_eq,
    integrable_map_measure (scaled_meas hf).aestronglyMeasurable q.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' residualJac_meas
      (ae_of_all _ fun x => lt_top_iff_ne_top.mpr (residualJac_ne x))]
  apply hi.integrableOn.integrable.congr
  filter_upwards [ae_restrict_mem (domain_meas d N)] with x hx
  exact (scaled_cancel h hx).symm

theorem push_integral (h : LinkBox d) (hf : Measurable F)
    (ho : ∀ z, z ∉ Atlas.domain d N → F z = 0) :
    (∫ U, push hn d F U ∂law N) = ∫ z, F z := by
  have p := tree_law hn
  have q := h.array_law N
  unfold push
  rw [← integral_map p.measurable.aemeasurable
    ((scaled_meas (d := d) hf).indicator chart_meas).aestronglyMeasurable,
    p.map_eq,integral_indicator chart_meas,← q.map_eq,
    integral_map q.measurable.aemeasurable (scaled_meas hf).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul residualJac_meas
      (ae_of_all _ fun x => lt_top_iff_ne_top.mpr (residualJac_ne x)),
    ← integral_indicator (domain_meas d N)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hz : z ∈ Atlas.domain d N
    · rw [indicator_of_mem hz,scaled_cancel h hz]
    rw [indicator_of_notMem hz,ho _ hz]

end KSVacuum.Physical.Slice

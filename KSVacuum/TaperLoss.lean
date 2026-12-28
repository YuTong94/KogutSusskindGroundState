import KSVacuum.TaperShape

/-!
# The loss on an individual layer of width v
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas

variable {d : ℝ} {f g : Color → ℂ}
open Initialization Initialization.Cells
variable {S : ℕ} (hS : 2 ≤ S)
open Physical.Tensor
set_option maxRecDepth 5000

variable {v : ℝ}

def strip (v : ℝ) (p : Cell S) := cell p \ core v p

theorem strip_meas (v : ℝ) (p : Cell S) : MeasurableSet (strip v p) :=
  (cell_meas p).diff (core_meas v p)

include hS in
theorem strip_cost (hv : 0 < v) (hv' : 2*v ≤ mesh S) (p : Cell S) :
    volume.real (strip v p) * weight S^2 ≤ 6*v / mesh S := by
  have hm := mesh_pos hS
  have ht : volume (cell p) ≠ ⊤ := by rw [cell_volume]; finiteness
  rw [strip,measureReal_sdiff (core_sub hv.le p) (core_meas v p) ht,Measure.real,Measure.real,
    cell_volume,core_volume,ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal hm.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hv'),weight,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg v) (show 0 ≤ 12*mesh S - 8*v by linarith)]

def removed (v : ℝ) (p : Cell S) (x : Color) := (1-ramp v p x) • pixel p x

theorem removed_meas (v : ℝ) (p : Cell S) : Measurable (removed v p) :=
  (measurable_const.sub (ramp_cont v p).measurable).smul (pixel_meas p)

theorem removed_bound (v : ℝ) (p : Cell S) (x : Color) : ‖removed v p x‖ ≤ ‖pixel p x‖ := by
  obtain ⟨a,b⟩ := ramp_mem v p x
  rw [removed,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr b)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

theorem removed_energy (v d : ℝ) (p : Cell S) :
    IntegrableOn (fun x => ‖removed v p x‖^2) (ball (0 : Color) d) := by
  apply (pixel_energy d p).mono'
    (((removed_meas v p).norm.pow_const 2).aestronglyMeasurable)
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (removed_bound v p x) _

include hS in
theorem removed_cost (hd : reach S < d) (hv : 0 < v) (hv' : 2*v ≤ mesh S) (p : Cell S) :
    (∫ x in ball (0:Color) d, ‖removed v p x‖^2) ≤ 6*v / mesh S := by
  have sub : strip v p ⊆ ball (0:Color) d :=
    fun _ hx => mem_ball_zero_iff.mpr ((cell_radius hS hx.1).trans_lt hd)
  let f := (strip v p).indicator (fun _ => weight S ^ 2)
  have i : IsFiniteMeasure (volume.restrict (ball (0 : Color) d)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  have a : IntegrableOn f (ball (0:Color) d) :=
    (integrable_const _).indicator (strip_meas v p)
  refine (integral_mono (removed_energy v d p) a ?_).trans ?_
  · intro x
    by_cases hx : x ∈ cell p
    · by_cases h : x ∈ core v p
      · simp [removed,ramp_one hv hv' h,f,strip,h]
      have e := pow_le_pow_left₀ (norm_nonneg _) (removed_bound v p x) 2
      simpa [f,strip,hx,h,pixel] using e
    simp [removed,pixel,f,strip,hx]
  unfold f
  rw [integral_indicator (strip_meas v p),Measure.restrict_restrict (strip_meas v p),
    inter_eq_left.mpr sub,setIntegral_const,smul_eq_mul]
  exact strip_cost hS hv hv' p

end KSVacuum.Atlas

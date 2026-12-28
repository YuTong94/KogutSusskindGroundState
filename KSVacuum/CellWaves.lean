import KSVacuum.CellBoxes
import KSVacuum.ProductWaves

/-!
# A concrete isometry from three-digit strings into one-link Haar space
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

def weight (S : ℕ) := (Real.sqrt (mesh S ^ 3))⁻¹

def pixel (p : Cell S) : Color → ℂ :=
  (cell p).indicator (fun _ => (weight S : ℂ))

theorem pixel_meas (p : Cell S) : Measurable (pixel p) :=
  measurable_const.indicator (cell_meas p)

theorem pixel_energy (d : ℝ) (p : Cell S) :
    IntegrableOn (fun x => ‖pixel p x‖^2) (ball (0 : Color) d) := by
  have i : IsFiniteMeasure (volume.restrict (ball (0 : Color) d)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  apply Integrable.of_bound ((pixel_meas p).norm.pow_const 2).aestronglyMeasurable
    (‖(weight S:ℂ)‖^2)
  apply ae_of_all
  intro x
  by_cases h : x ∈ cell p <;> simp [pixel,h,sq_nonneg]

namespace LinkBox
variable (h : LinkBox d)

def state (p : Cell S) : Single :=
  (h.wrap_mem (pixel_meas p) (pixel_energy d p)).toLp _

theorem state_ae (p : Cell S) : ⇑(h.state p) =ᵐ[linkHaar] wrap d (pixel p) :=
  (h.wrap_mem (pixel_meas p) (pixel_energy d p)).coeFn_toLp

theorem state_inner (p q : Cell S) :
    ⟪h.state p,h.state q⟫_ℂ =
      ∫ x in ball (0 : Color) d, ⟪pixel p x,pixel q x⟫_ℂ := by
  rw [L2.inner_def,← h.wrap_inner (pixel_meas p) (pixel_meas q)]
  apply integral_congr_ae
  filter_upwards [h.state_ae p,h.state_ae q] with z a b
  rw [a,b]

include hS in
theorem state_norm (hd : reach S < d) (p : Cell S) : ⟪h.state p,h.state p⟫_ℂ = 1 := by
  have hp := mesh_pos hS
  have sub : cell p ⊆ ball (0:Color) d :=
    fun _ hx => mem_ball_zero_iff.mpr ((cell_radius hS hx).trans_lt hd)
  have k : (fun x => ⟪pixel p x,pixel p x⟫_ℂ) =
      (cell p).indicator (fun _ => ((weight S)^2:ℝ) : Color → ℂ) := by
    funext x
    by_cases hx : x ∈ cell p <;> simp [pixel,hx,sq,abs_of_nonneg (show 0 ≤ weight S by unfold weight; positivity)]
  rw [state_inner,k,integral_indicator (cell_meas p),Measure.restrict_restrict
    (cell_meas p),inter_eq_left.mpr sub,setIntegral_const,Measure.real,cell_volume,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hp.le,Complex.real_smul,← Complex.ofReal_mul,
    weight,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity),Complex.ofReal_one]

include hS in
theorem state_ortho (hd : reach S < d) : Orthonormal ℂ (h.state (S := S)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro p q
  by_cases e : p = q
  · rw [ite_eq_left e,e,h.state_norm hS hd]
  rw [ite_eq_right e,h.state_inner]
  have k (x) : ⟪pixel p x,pixel q x⟫_ℂ = 0 := by
    by_cases hp : x ∈ cell p
    · have hq : x ∉ cell q := fun hq => e (cell_unique hS hp hq)
      simp [pixel,hq]
    simp [pixel,hp]
  simp only [k,integral_zero]

def cellMap (hd : reach S < d) : LocalMap (Cell S) :=
  let F : EuclideanSpace ℂ (Cell S) →ₗ[ℂ] Single := {
    toFun v := ∑ p, v p • h.state p
    map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' c x := by simp [Finset.smul_sum,mul_smul] }
  F.isometryOfInner fun v w => by
    rw [PiLp.inner_apply]
    exact synthesis_inner (h.state_ortho hS hd) v.ofLp w.ofLp

end LinkBox
end KSVacuum.Atlas

import KSVacuum.MicroEulerDeviation

/-!
# A volume-independent estimate on each three-component gradient of the interaction
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}

def excess (r s : ℝ) (X Y : State N M) := energy r s X Y - sigma X Y / s

variable (h : Near r (actual X) (actual Y) (uniform N M (s^2))) (u : Short r)
include h u

theorem Near.excess_angular (e : SpatialEdge N M) (i : Fin 3) :
    angular e i (excess r s X) Y =
      4 * ⟪terminalSpeed r s X Y e - freeSpeed X Y 1 e,Atlas.gen i * actual Y e⟫ / s := by
  have d := h.field_deriv u (vary_zero Y e i) (vary_deriv Y e i)
    (Eventually.of_forall fun _ => actual_unit _)
  rw [momentum_at] at d
  rw [inner_sub_left,mul_sub,sub_div]
  exact (d.sub ((h.sigma_deriv u e i).div_const s)).deriv

theorem Near.excess_length (e : SpatialEdge N M) :
    ∑ i, (angular e i (excess r s X) Y)^2 =
      4 * ‖terminalSpeed r s X Y e - freeSpeed X Y 1 e‖^2 / s^2 := by
  have b := h.free.solves.path.orthogonal (h.free.sphere u) 1 e
  rw [h.free.solves.last,h.free_arc.2] at b
  have c : ⟪actual Y e,terminalSpeed r s X Y e - freeSpeed X Y 1 e⟫ = 0 := by
    rw [inner_sub_right,h.end_orthogonal u,b,sub_zero]
  simp only [h.excess_angular u,div_pow]
  rw [← sum_div,axis_sum (actual_unit Y e) c]

theorem Near.excess_bound (p : 0 < s) (e : SpatialEdge N M) :
    Real.sqrt (∑ i, (angular e i (excess r s X) Y)^2) ≤ 2*magneticConstant*s := by
  have q := magneticConstant_nonneg
  rw [h.excess_length u]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(div_le_iff₀ (by positivity : 0 < s^2)).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (h.terminal_difference e) 2) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

end KSVacuum.Physical.MicroEuler

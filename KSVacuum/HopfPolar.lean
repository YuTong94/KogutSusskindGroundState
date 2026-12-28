import KSVacuum.HopfMatrix

/-!
# Polar correction of the midpoint evaluation matrix without dimension loss
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Finset
open scoped InnerProductSpace ComplexConjugate
variable {M n N : ℕ} [NeZero M]
open Initialization.Polar

variable {r : ℝ}

def defect (n : ℕ) (r : ℝ) := 90*((n:ℝ)+1)^4*r

theorem defect_nonneg (n : ℕ) (h : 0 ≤ r) : 0 ≤ defect n r := by unfold defect; positivity

structure Mesh (M n : ℕ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  small : r ≤ 1
  width : 1/(M:ℝ) ≤ r^2
  accurate : defect n r < 1

theorem lp_error {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {v w : Lp ℂ 2 μ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, ‖v x - w x‖ ≤ b) : ‖v-w‖ ≤ b := by
  apply le_of_sq_le_sq _ hb
  rw [norm_integral]
  have e := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable (v-w)).aestronglyMeasurable).mp (Lp.memLp _)
  refine (integral_mono_ae e (integrable_const (b^2)) ?_).trans_eq (by simp)
  filter_upwards [h,Lp.coeFn_sub v w] with x l k
  rw [k]
  exact pow_le_pow_left₀ (norm_nonneg _) l 2

def normalized {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →ₗ[ℂ] F) {δ : ℝ} (h : Initialization.Polar.Near A δ) (hp : 0 ≤ δ) (hd : δ < 1) :
    {U : E →ₗᵢ[ℂ] F // ∀ x, ‖A x - U x‖ ≤ δ * ‖x‖} :=
  ⟨Initialization.Polar.isometry A h hd,Initialization.Polar.error A h hp hd⟩

namespace Mesh
variable (h : Mesh M n r)
include h

theorem error (v : Coeffs n) :
    ‖exactLink M n v - decode M (matrix M n v)‖ ≤ defect n r * ‖v‖ := by
  apply lp_error (mul_nonneg (defect_nonneg n h.nonneg) (norm_nonneg _))
  filter_upwards [exact_ae v,matrix_ae v] with x a b
  rw [a,b]
  have k := sample_variation (synth_mem v) x h.nonneg h.small h.width
  rw [synth_norm] at k
  exact k

theorem near : Initialization.Polar.Near (matrix M n) (defect n r) := by
  intro v
  have e := (abs_norm_sub_norm_le _ _).trans (h.error v)
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map,abs_sub_comm] at e
  exact e

def polar : {U : Coeffs n →ₗᵢ[ℂ] Grid M //
    ∀ v, ‖matrix M n v - U v‖ ≤ defect n r * ‖v‖} :=
  normalized (matrix M n) h.near (defect_nonneg n h.nonneg) h.accurate

theorem correction (v : Coeffs n) :
    ‖matrix M n v - h.polar.val v‖ ≤ defect n r * ‖v‖ := by
  exact h.polar.property v

def gridLink := (decode M).comp h.polar.val

theorem corrected (v : Coeffs n) :
    ‖exactLink M n v - h.gridLink v‖ ≤ 2*defect n r * ‖v‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (decode M (matrix M n v)) _).trans
  change _ + ‖decode M (matrix M n v) - decode M (h.polar.val v)‖ ≤ _
  rw [← map_sub,LinearIsometry.norm_map,two_mul,add_mul]
  exact add_le_add (h.error v) (h.correction v)

end Mesh

end KSVacuum.Quadrature.Hopf

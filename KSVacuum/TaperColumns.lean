import KSVacuum.TaperLoss

/-!
# Uniform taper error for arbitrary superpositions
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

theorem disjoint_sq {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    (u : ι → E) (h : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0) :
    ‖∑ i, u i‖^2 = ∑ i, ‖u i‖^2 := by
  classical
  have k : ⟪∑ i, u i,∑ j, u j⟫_ℂ = ∑ i, ⟪u i,u i⟫_ℂ := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => h i j hj.symm)]
  simp only [inner_self_eq_norm_sq_to_K] at k
  exact_mod_cast k

namespace LinkBox
variable (h : LinkBox d) {v : ℝ}

def lossWave (v : ℝ) (p : Cell S) : Single :=
  (h.wrap_mem (removed_meas v p) (removed_energy v d p)).toLp _

theorem loss_ae (v : ℝ) (p : Cell S) : ⇑(h.lossWave v p) =ᵐ[linkHaar] wrap d (removed v p) :=
  (h.wrap_mem (removed_meas v p) (removed_energy v d p)).coeFn_toLp

theorem loss_inner (v : ℝ) (p q : Cell S) :
    ⟪h.lossWave v p,h.lossWave v q⟫_ℂ =
      ∫ x in ball (0 : Color) d, ⟪removed v p x,removed v q x⟫_ℂ := by
  rw [L2.inner_def,← h.wrap_inner (removed_meas v p) (removed_meas v q)]
  apply integral_congr_ae
  filter_upwards [h.loss_ae v p,h.loss_ae v q] with z a b
  rw [a,b]

include hS in
theorem loss_sq (hd : reach S < d) (hv : 0 < v) (hv' : 2*v ≤ mesh S) (p : Cell S) :
    ‖h.lossWave v p‖^2 ≤ 6*v / mesh S := by
  have e := h.loss_inner v p p
  simp only [inner_self_eq_norm_sq_to_K] at e
  have q : ‖h.lossWave v p‖^2 = ∫ x in ball (0:Color) d, ‖removed v p x‖^2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    exact_mod_cast e
  rw [q]
  exact removed_cost hS hd hv hv' p

include hS in
theorem loss_orthogonal (v : ℝ) {p q : Cell S} (e : p ≠ q) :
    ⟪h.lossWave v p,h.lossWave v q⟫_ℂ = 0 := by
  rw [loss_inner]
  have k (x) : ⟪removed v p x,removed v q x⟫_ℂ = 0 := by
    by_cases hp : x ∈ cell p
    · have hq : x ∉ cell q := fun hq => e (cell_unique hS hp hq)
      simp [removed,pixel,hq]
    simp [removed,pixel,hp]
  simp only [k,integral_zero]

def faded (hd : reach S < d) (v : ℝ) (a : EuclideanSpace ℂ (Cell S)) : Single :=
  h.cellMap hS hd a - ∑ i, a i • h.lossWave v i

theorem fade_error (hd : reach S < d) (hv : 0 < v) (hv' : 2*v ≤ mesh S)
    (a : EuclideanSpace ℂ (Cell S)) :
    ‖h.cellMap hS hd a - h.faded hS hd v a‖^2 ≤ (6*v/mesh S) * ‖a‖^2 := by
  rw [faded,sub_sub_cancel,disjoint_sq,EuclideanSpace.norm_sq_eq a,Finset.mul_sum]
  · apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.loss_sq hS hd hv hv' i) (sq_nonneg _)
  intro i j hij
  simp only [inner_smul_left,inner_smul_right,h.loss_orthogonal hS v hij,mul_zero]

end LinkBox
end KSVacuum.Atlas

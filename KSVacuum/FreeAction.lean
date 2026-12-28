import KSVacuum.ChartMeasurable

/-!
# Gaussian control from the Maxwell bound alone

The linear pin is the squared norm of a linear map on the actual
terminal coordinates. Its strength and the lower mesh bound provide
the second inequality used in the Gaussian extension.
-/

noncomputable section
open scoped Quaternion
open Real Finset
namespace KSVacuum.Weak
open Coordinates Hodge
variable {L M : ℕ} {ι : Type*} [Fintype ι] (hl : 0 < L)

def spatialMap (j : ι) : Space hl ι →ₗ[ℝ] Links where
  toFun z := spatial hl z j
  map_add' z y := by
    funext v i
    simp only [spatial,branchFill,Pi.add_apply]
    split
    · simp
    · ext <;> simp [angle]
  map_smul' c z := by
    funext v i
    simp only [spatial,branchFill,Pi.smul_apply,RingHom.id_apply]
    split
    · simp
    · ext <;> simp [angle]

theorem linearPin_continuous (r : Plan L M) (α δ x : ℝ) :
    Continuous (fun z : Space hl ι => linearPin r α δ x (spatial hl z)) := by
  have h (j : ι) (i : Axis) : Continuous (fun z => Linear.B r (spatial hl z j) i) := by
    let P : Space hl ι →ₗ[ℝ] ℍ := (LinearMap.proj i).comp
      ((Linear.periodMap r).comp (spatialMap hl j))
    exact P.continuous_of_finiteDimensional
  apply continuous_const.mul
  exact continuous_finsetSum _ fun j _ => ((h j .x).norm.pow 2).add ((h j .y).norm.pow 2)

theorem linearPin_half (r : Plan L M) (α δ x : ℝ) (z : Space hl ι) :
    linearPin r α δ x (spatial hl ((2:ℝ)⁻¹ • z)) = linearPin r α δ x (spatial hl z)/4 := by
  have he (j : ι) : spatial hl ((2:ℝ)⁻¹ • z) j = (2:ℝ)⁻¹ • spatial hl z j :=
    map_smul (spatialMap hl j) _ z
  unfold linearPin
  rw [mul_div_assoc _ _ (4:ℝ),sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [pinMass,he,Linear.B_smul,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  ring

variable {hl : 0 < L} {x α δ C : ℝ} {τ : ι → ι} {O : ι → ℍ →ₗᵢ[ℝ] ℍ}
  {F : Space hl ι → ℝ}

structure Maxwell (hl : 0 < L) (τ : ι → ι) (O : ι → ℍ →ₗᵢ[ℝ] ℍ)
    (x C : ℝ) (F : Space hl ι → ℝ) : Prop where
  continuous : Continuous F
  half : ∀ z, F ((2:ℝ)⁻¹ • z) = F z/4
  coercive : ∀ z, (∑ j, (layers hl τ O).fieldCost z j) ≤ C*x * F z

namespace Maxwell
variable (h : Maxwell hl τ O x C F)
include h

theorem nonneg (hx : 0 < x) (hc : 0 < C) (z : Space hl ι) : 0 ≤ F z := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos hc hx)
  exact (sum_nonneg fun _ _ =>
    add_nonneg (mass_nonneg _ _) (Linear.totalMass_nonneg _ _)).trans (h.coercive z)

theorem quadratic (r : Plan L M) (hx : 0 < x) (hr : 1 ≤ R x)
    (ha : 1/2 ≤ α) (hc : 0 < C) (hd : 0 < δ) (hh : 4 ≤ C*δ*R x^2) :
    Quadratic (freeAction hl r α δ x F) (60*(L:ℝ)^6*(C*x+C*R x^2*x)) := by
  let P (z : Space hl ι) := ∑ j, pinMass r (spatial hl z j)
  have hP (z) : 0 ≤ P z := sum_nonneg fun _ _ => by unfold pinMass; positivity
  have hR : 0 < R x := by linarith
  have hα : 0 < α := by linarith
  have he (z) : 0 ≤ linearPin r α δ x (spatial hl z) := mul_nonneg (by positivity) (hP z)
  apply (layers hl τ O).quadratic r (Q := freeAction hl r α δ x F) hl
    (h.continuous.add (linearPin_continuous hl r α δ x)) _
    (by positivity : 0 < C*x) (by positivity : 0 < C*R x^2*x)
  · intro z
    exact (h.coercive z).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (he z)) (by positivity))
  · intro z
    have k : 1 ≤ C*R x^2*x * (α*δ/(2*x)) := by
      field_simp
      linarith [mul_le_mul_of_nonneg_left hh hα.le]
    refine (le_mul_of_one_le_left (hP z) k).trans ?_
    rw [mul_assoc (C*R x^2*x)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h.nonneg hx hc z)) (by positivity)
  · intro z
    rw [freeAction,freeAction,h.half,linearPin_half,add_div]

end Maxwell
end KSVacuum.Weak

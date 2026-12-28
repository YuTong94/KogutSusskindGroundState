import KSVacuum.ResidualMap
import KSVacuum.FrequencyCeiling

/-!
# Inverse square root of the actual pinned stiffness

Construction by the orthonormal eigenbasis. Squaring and composing
with the stiffness gives the identity on the transverse subspace.
-/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace KSVacuum.Initialization
open Oscillator

variable {N m M : ℕ} (hn : 0 < N) (r : Plan N M)

def inverseRoot : Space N →ₗ[ℝ] Space N where
  toFun u := ∑ i, ((freq hn r 1 i)⁻¹ * ⟪basis hn r 1 i,u⟫_ℝ) • basis hn r 1 i
  map_add' _ _ := by simp only [inner_add_right,mul_add,add_smul,sum_add_distrib]
  map_smul' c u := by
    rw [smul_sum]
    exact sum_congr rfl fun _ _ => by
      rw [real_inner_smul_right,RingHom.id_apply,smul_smul,mul_left_comm]

private theorem pair_aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v b : E) (t : ℝ) :
    ⟪u,(t * ⟪b,v⟫_ℝ) • b⟫_ℝ = t * (⟪b,u⟫_ℝ * ⟪b,v⟫_ℝ) := by
  rw [real_inner_smul_right,real_inner_comm u]
  ring

theorem root_pair (u v : Space N) :
    ⟪u,inverseRoot hn r v⟫_ℝ =
      ∑ i, (freq hn r 1 i)⁻¹ * (⟪basis hn r 1 i,u⟫_ℝ * ⟪basis hn r 1 i,v⟫_ℝ) := by
  change ⟪u,∑ i, ((freq hn r 1 i)⁻¹ * ⟪basis hn r 1 i,v⟫_ℝ) • basis hn r 1 i⟫_ℝ = _
  rw [inner_sum]
  exact sum_congr rfl fun i _ => pair_aux u v (basis hn r 1 i) _

theorem root_symm : (inverseRoot hn r).IsSymmetric := by
  intro u v
  rw [real_inner_comm,root_pair,root_pair]
  exact sum_congr rfl fun _ _ => by rw [mul_comm (inner ℝ _ v)]

theorem inverse_mode (j : Index N) :
    inverseRoot hn r (basis hn r 1 j) = (freq hn r 1 j)⁻¹ • basis hn r 1 j := by
  classical
  simp only [inverseRoot,coe_mk,AddHom.coe_mk,OrthonormalBasis.inner_eq_ite]
  simp [mul_ite,ite_smul]

theorem inverse_identity (u : Space N) :
    inverseRoot hn r (inverseRoot hn r (stiffnessMap hn r 1 u)) = u := by
  have h (i : Index N) := positive_floor hn r (by norm_num : (1:ℝ)/4 ≤ 1) le_rfl i
  rw [← (basis hn r 1).sum_repr u,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hp : 0 < freq hn r 1 i := lt_of_lt_of_le (by norm_num) (h i)
  simp only [map_smul,eigen hn r zero_le_one,inverse_mode,smul_smul]
  congr 1
  field_simp

theorem root_interval {b : ℝ} (u : Space N) (hB : ∀ i, freq hn r 1 i ≤ b) :
    b⁻¹*‖u‖^2 ≤ ⟪u,inverseRoot hn r u⟫_ℝ ∧ ⟪u,inverseRoot hn r u⟫_ℝ ≤ 5/2*‖u‖^2 := by
  have h (i : Index N) := positive_floor hn r (by norm_num : (1:ℝ)/4 ≤ 1) le_rfl i
  have h' (i : Index N) : 0 < freq hn r 1 i := lt_of_lt_of_le (by norm_num) (h i)
  rw [root_pair,← (basis hn r 1).sum_sq_inner_right u,mul_sum,mul_sum]
  simp_rw [← sq]
  constructor
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa only [one_div] using one_div_le_one_div_of_le (h' i) (hB i)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [one_div,inv_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2/5) (h i)

variable (m : ℕ) (hm : 1 < m)

theorem inverse_bounds (u : Space N) :
    let D := inverseRoot hn (Plan.manuscript m hm N).2
    ((3+6*(m:ℝ))*N)⁻¹*‖u‖^2 ≤ ⟪u,D u⟫_ℝ ∧ ⟪u,D u⟫_ℝ ≤ 5/2*‖u‖^2 := by
  exact root_interval hn _ u (freq_upper hn m hm zero_le_one le_rfl)

end KSVacuum.Initialization

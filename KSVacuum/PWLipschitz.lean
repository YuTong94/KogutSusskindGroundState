import KSVacuum.PWWeights

/-!
# Pointwise Lipschitz constants from unitary diagonalization
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

variable {n : ℕ}

theorem spin_sandwich (u z v : GroupQ) (hz : B z = 0) (r s : At n) :
    spin (u*z*v) r s - spin (u*v) r s =
    ∑ i, (character i z-1) * spin u r i * spin v i s := by
  rw [spin_mul,spin_mul u v,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [spin_mul]
  simp only [diag_spin z hz,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

theorem spin_sandwich_le (u z v : GroupQ) (hz : B z = 0) (r s : At n) :
    ‖spin (u*z*v) r s - spin (u*v) r s‖ ≤ n*‖reprQ z - 1‖ := by
  rw [spin_sandwich u z v hz]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : At n, (n*‖reprQ z - 1‖) * ((‖spin u r i‖^2 + ‖spin v i s‖^2)/2) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_mul,mul_assoc]
      exact mul_le_mul (character_bound _ hz i) (by
        nlinarith only [sq_nonneg (‖spin u r i‖ - ‖spin v i s‖)]) (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_sum,← sum_div,sum_add_distrib,spin_row_norm,spin_column_norm]
      ring

theorem spin_lip (p q : GroupQ) (r s : At n) :
    ‖spin p r s - spin q r s‖ ≤ n*‖reprQ p - reprQ q‖ := by
  obtain ⟨u,z,hz,h⟩ := diagonalize (p*q⁻¹)
  let v := u⁻¹*q
  have ep : p = u*z*v := by rw [← inv_mul_cancel_right p q,h]; simp only [v,mul_assoc]
  have eq : q = u*v := by simp [v]
  have e : ‖reprQ p - reprQ q‖ = ‖reprQ z - 1‖ := by
    have k : reprQ p - reprQ q = reprQ u * (reprQ z - 1) * reprQ v := by
      rw [ep,eq,map_mul reprQ (u*z) v,map_mul reprQ u z,map_mul reprQ u v,mul_sub,mul_one,sub_mul]
    rw [k,norm_mul,norm_mul,repr_unit,repr_unit,one_mul,mul_one]
  rw [e,ep,eq]
  exact spin_sandwich_le _ _ _ hz _ _

theorem psi_lip (p q : GroupQ) (r s : At n) :
    ‖psi r s p - psi r s q‖ ≤
      Real.sqrt ((n:ℝ)+1)*n*‖reprQ p - reprQ q‖ := by
  rw [psi_spin,psi_spin,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (spin_lip _ _ _ _) (Real.sqrt_nonneg _)

end KSVacuum.Physical.PW

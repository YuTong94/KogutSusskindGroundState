import KSVacuum.SelectionMachine
import KSVacuum.SelectionReport
import KSVacuum.BranchError

/-!
# Adding errors in unnormalized coherent branches
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection.Implementation
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {δ η : ℝ}

omit [InnerProductSpace ℂ E] in
theorem triangle (u v w : α → E) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (d : ∑ i, ‖u i - v i‖^2 ≤ δ^2) (e : ∑ i, ‖v i - w i‖^2 ≤ η^2) :
    ∑ i, ‖u i - w i‖^2 ≤ (δ+η)^2 := by
  have c : ∑ i, ‖u i - v i‖ * ‖v i - w i‖ ≤ δ*η := by
    apply le_of_sq_le_sq _ (mul_nonneg hd he)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul d e (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∑ i, (‖u i-v i‖ + ‖v i-w i‖)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ = ∑ i, ‖u i-v i‖^2 + 2*(∑ i, ‖u i-v i‖ * ‖v i-w i‖) + ∑ i, ‖v i-w i‖^2 := by
      simp only [add_sq,mul_assoc,sum_add_distrib,← mul_sum]
    _ ≤ _ := by linarith only [c,d,e]

theorem effect_diff (D : Effect E) (x y : E) :
    |D.value x - D.value y| ≤ ‖x-y‖ * (‖x‖+‖y‖) := by
  have a : ‖⟪x-y,D.op x⟫_ℂ‖ ≤ ‖x-y‖ * ‖x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (apply_contract D.bound x) (norm_nonneg _))
  have b : ‖⟪y,D.op (x-y)⟫_ℂ‖ ≤ ‖x-y‖ * ‖y‖ :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (apply_contract D.bound _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have e : ⟪x,D.op x⟫_ℂ - ⟪y,D.op y⟫_ℂ = ⟪x-y,D.op x⟫_ℂ + ⟪y,D.op (x-y)⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    abel
  rw [Effect.value,Effect.value,← Complex.sub_re,e,mul_add]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add a b))

end KSVacuum.Measurement.Selection.Implementation

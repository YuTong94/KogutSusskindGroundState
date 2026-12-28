import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Synthesis in a finite orthonormal family
-/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace KSVacuum.Initialization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type} [Fintype ι] {u : ι → E}

theorem synthesis_inner (h : Orthonormal ℂ u) (v w : ι → ℂ) :
    ⟪∑ i, v i • u i, ∑ i, w i • u i⟫_ℂ = ∑ i, ⟪v i,w i⟫_ℂ := by
  classical
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  simp only [inner_sum,inner_smul_left,inner_smul_right,orthonormal_iff_ite.mp h]
  simp [RCLike.inner_apply,mul_comm]

theorem synthesis_sq (h : Orthonormal ℂ u) (v : ι → ℂ) :
    ‖∑ i, v i • u i‖^2 = ∑ i, ‖v i‖^2 := by
  have e := synthesis_inner h v v
  simp only [inner_self_eq_norm_sq_to_K] at e
  exact_mod_cast e

end KSVacuum.Initialization

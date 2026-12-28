import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A finite rank bound for sums of response energies

The estimate is for any orthonormal family, including a proper
subspace. It will be used both for averaging windows and for B.
-/

noncomputable section
open Finset Module
namespace KSVacuum.Oscillator
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem dual_bound (L : E →ₗ[ℝ] F) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : ∀ x, C * ‖L x‖^2 ≤ D * ‖x‖^2) {y : F} (hy : ‖y‖ = 1) :
    C * ‖LinearMap.adjoint L y‖^2 ≤ D := by
  let x := LinearMap.adjoint L y
  change C * ‖x‖^2 ≤ D
  have e : ‖x‖^2 ≤ ‖L x‖ := by
    have a : ‖x‖^2 = inner ℝ y (L x) := by
      rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [a]
    simpa [hy] using (le_abs_self _).trans (abs_real_inner_le_norm y (L x))
  rcases (sq_nonneg ‖x‖).eq_or_lt with hz | hp
  · rwa [← hz,mul_zero]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le e _) hc).trans (h x)

theorem rank_energy [Fintype ι] {v : ι → E} (hv : Orthonormal ℝ v)
    (L : E →ₗ[ℝ] F) {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : ∀ x, C * ‖L x‖^2 ≤ D * ‖x‖^2) :
    C * (∑ j, ‖L (v j)‖^2) ≤ finrank ℝ F * D := by
  let b := stdOrthonormalBasis ℝ F
  have e (x : F) : ‖x‖^2 = ∑ i, ‖inner ℝ x (b i)‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq, real_inner_comm (b i)]
  simp_rw [e, ← LinearMap.adjoint_inner_right]
  rw [sum_comm, mul_sum]
  have k (i : Fin (finrank ℝ F)) :
      C * (∑ j, ‖inner ℝ (v j) (LinearMap.adjoint L (b i))‖^2) ≤ D :=
    (mul_le_mul_of_nonneg_left (hv.sum_inner_products_le _) hc).trans
      (dual_bound L hc hd h (b.orthonormal.norm_eq_one i))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => k i)

end KSVacuum.Oscillator

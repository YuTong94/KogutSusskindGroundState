import KSVacuum.MicroLocalSchwarz
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import KSVacuum.VarianceRootCost

/-!
# Uniform real Fréchet derivative estimates from a complex neighborhood
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open Perturbed.Variance.Roots
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R C : ℝ} {x : E}

def higher : ℕ → ℝ → ℝ → ℝ
  | 0, _, A => A
  | n+1, r, A => higher n (r/2) (2*A/(r/2))

theorem higher_bound (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} (h : 0 < R)
    (d : ∀ y ∈ ball x R, ContDiffAt ℂ ∞ f y) (b : ∀ y ∈ ball x R, ‖f y‖ ≤ C) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ higher n R C := by
  induction n generalizing R C F with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact b x (mem_ball_self h)
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,higher]
    apply ih (half_pos h)
    · intro y hy
      exact (d y (ball_subset_ball (half_le_self h.le) hy)).fderiv_right (by simp)
    intro y hy
    have sub : ball y (R/2) ⊆ ball x R := by
      intro z hz
      rw [mem_ball] at hz hy ⊢
      exact (dist_triangle z y x).trans_lt (by linarith)
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball
      (fun z hz => ((d z (sub hz)).differentiableAt (by simp)).differentiableWithinAt)
      ?_ (half_pos h)
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (b z (sub hz)) (b y (sub (mem_ball_self (half_pos h)))))

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem costed_complex {f : E → F} (h : 0 < R)
    (d : ∀ y ∈ ball x R, ContDiffAt ℂ ∞ f y) (b : ∀ y ∈ ball x R, ‖f y‖ ≤ C) :
    Costed (fun n => higher n R C) x f := by
  have v := d x (mem_ball_self h)
  refine ⟨v.restrict_scalars ℝ,fun n => ?_⟩
  have t : ContDiffAt ℂ n f x := v.of_le (by simp)
  rw [← t.restrictScalars_iteratedFDeriv (𝕜 := ℝ),Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars]
  exact higher_bound n h d b

end KSVacuum.Physical.MicroEuler.Locality

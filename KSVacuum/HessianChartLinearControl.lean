import KSVacuum.HessianChartSensitivity
import KSVacuum.ImplicitJetGraph

/-!
# Uniform inverse bound for the linearized parent and free equation together
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}
variable {y : I → ℝ} {h : (I → ℝ) → ℝ}
open Metric
variable {G : Grid I} {c M R L₀ : ℝ}
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → (I → ℝ) → ℝ} {a : E}

def jointCost (S C : ℝ) := 1 + S * (1+C)

theorem triangular_bound (T : E × (I → ℝ) →L[ℝ] (I → ℝ))
    (c₀ : 0 ≤ C) (s₀ : 0 ≤ B) (b : ‖T‖ ≤ C)
    (l : ∀ y, ‖y‖ ≤ B * ‖T (0,y)‖) (z : E × (I → ℝ)) :
    ‖z‖ ≤ jointCost B C * (‖z.1‖ + ‖T z‖) := by
  have n : ‖T (z.1,0)‖ ≤ C * ‖z.1‖ := by
    apply (T.le_opNorm _).trans
    simpa using mul_le_mul_of_nonneg_right b (norm_nonneg z.1)
  have e : ‖T (0,z.2)‖ ≤ ‖T z‖ + C * ‖z.1‖ := by
    rw [show ((0,z.2) : E × (I → ℝ)) = z - (z.1,0) by ext <;> simp,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl n)
  have p : ‖T z‖ + C * ‖z.1‖ ≤ (1+C) * (‖z.1‖ + ‖T z‖) := by
    nlinarith [mul_nonneg c₀ (norm_nonneg (T z)),norm_nonneg z.1]
  rw [Prod.norm_def,jointCost,add_mul,one_mul,mul_assoc]
  refine max_le ?_ ?_
  · exact (le_add_of_nonneg_right (norm_nonneg (T z))).trans
      (le_add_of_nonneg_right (by positivity))
  · exact ((l z.2).trans (mul_le_mul_of_nonneg_left (e.trans p) s₀)).trans
      (le_add_of_nonneg_left (by positivity))

theorem Well.free_norm (w : Well G α c M V R L₀ s f) (y : I → ℝ) :
    ‖y‖ ≤ sensitivity α c M V s * ‖linear (matrix f (point R f)) y‖ := by
  have t := w.localized
  have p := (t.stationary w.family.geometry w.family.volume).1.norm (half_pos t.range.1).le
    w.sensitivity_nonneg (matrix f (point R f) *ᵥ y)
  rwa [mulVec_mulVec,nonsing_inv_mul _ (unit t.positive t.gap),one_mulVec] at p

theorem Well.graph_lower (w : Well G α c M V R L₀ s (F a))
    (p : DifferentiableAt ℝ (jointForce F) (a,point R (F a)))
    (b : ‖fderiv ℝ (jointForce F) (a,point R (F a))‖ ≤ C) (z : E × (I → ℝ)) :
    ‖z‖ ≤ jointCost (sensitivity α c M V s) C *
      (‖z.1‖ + ‖fderiv ℝ (jointForce F) (a,point R (F a)) z‖) := by
  refine triangular_bound _ ((norm_nonneg _).trans b) w.sensitivity_nonneg b (fun y => ?_) z
  have e := w.free_norm y
  rw [← free_partial (w.smooth _ w.basin.mem) p] at e
  exact e

end KSVacuum.Hessian.Coordinates

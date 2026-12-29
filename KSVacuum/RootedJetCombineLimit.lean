import KSVacuum.RootedJetMatrixProduct

/-!
# Exact composition after removing the intermediate truncation
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T n m l k : ℕ} {β E μ C : ℝ}
  (x v : Energy.Lattice) (i a : Series.Slot)
variable {n' m' l' : ℕ} (τ : LiftTower N M T n m l) (σ : LiftTower n m l n' m' l')
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']

namespace LiftTower

theorem limit_comparison {F G : ℕ → ℝ} {t b d : ℝ} (p : 0 < μ)
    (e : ∀ j, |F j - G j| ≤ b * exp (-(μ/2)*j) * d) (s : Tendsto G atTop (𝓝 t)) :
    limUnder atTop F = t := by
  have u : Tendsto (fun j : ℕ => -(μ/2) * (j:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos p))
  have L : Tendsto (fun j : ℕ => b * exp (-(μ/2)*j) * d) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      ((Real.tendsto_exp_atBot.comp u).const_mul b).mul_const d
  have r := s.sub L
  have w := s.add L
  rw [sub_zero] at r
  rw [add_zero] at w
  apply Tendsto.limUnder_eq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le r w ?_ ?_
  · intro j
    have z := (abs_le.mp (e j)).1
    dsimp only
    linarith only [z]
  · intro j
    have z := (abs_le.mp (e j)).2
    dsimp only
    linarith only [z]

variable {τ : LiftTower N M T n m l} {σ : LiftTower n m l n' m' l'}
  (h : τ.Bounds β E) (w : σ.Bounds β E) (p : 0 < μ) (q : μ ≤ β/2/2/2)
  {D : ℝ} (b : σ.Directions D) (e : τ.Gauge)

include h w p q b e in
theorem combine_limit :
    (τ.thenLift σ).limitRow x = rowCompose (τ.limitRow x) (σ.limitRow (τ.parent x)) := by
  funext i a
  exact limit_comparison p (matrix_error x i a τ σ h w p q b e)
    (product_convergence x i a h p q w)

end LiftTower

end KSVacuum.Haar.Forest.Rect.Mesh

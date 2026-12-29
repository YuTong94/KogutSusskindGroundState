import KSVacuum.LocalJetChartLog

/-!
# Nondegeneracy of the entire segment from the square root to the chart Jacobian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ} {k n : ℕ}
  {G : Hessian.Grid I} {Q : (I → ℝ) → Mat I} {P D : Mat I}
  {F Y : (I → ℝ) → I → ℝ} {α β B C V c M L R t : ℝ}

def blend (P D : Mat I) (t : ℝ) := (1-t) • P + t • D

theorem blend_frozen (a : Frozen F P R C) (b : Frozen Y P R C) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Frozen (fun y => (1-t) • F y + t • Y y) P R C := by
  refine ⟨a.nonneg,a.invertible,a.bound,?_⟩
  intro y hy z hz
  have w : (1-t) • F y + t • Y y - ((1-t) • F z + t • Y z) - P *ᵥ (y-z) =
      (1-t) • (F y - F z - P *ᵥ (y-z)) + t • (Y y - Y z - P *ᵥ (y-z)) := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [w]
  have u := sub_nonneg.mpr ht.2
  have l := mul_le_mul_of_nonneg_left (a.small y hy z hz) u
  have r := mul_le_mul_of_nonneg_left (b.small y hy z hz) ht.1
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) a.nonneg).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg u,Real.norm_of_nonneg ht.1]
  linarith only [l,r]

theorem frozen_at (q : Family G α c M V k R L Q) (s : Small V α c M k L R)
    (hx : x ∈ closedBall 0 R) :
    Frozen (linear (CFC.sqrt (Q x))) (CFC.sqrt (Q 0)) R (rootCost V α c M k) := by
  have f := q.frozen s
  refine ⟨f.nonneg,f.invertible,f.bound,?_⟩
  intro y _ z _
  rw [← map_sub,linear_apply,← sub_mulVec]
  have h := q.change hx (mem_closedBall_self q.radius) (y-z)
  rw [sub_zero] at h
  apply (mul_le_mul_of_nonneg_left h f.nonneg).trans
  have u := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
    (mul_nonneg (q.center.sqrtSlope_nonneg q.volume k) q.constant)
  have v : sqrtSlope V α c M k * (L * ‖x‖) ≤ 2*sqrtSlope V α c M k*L*R := by
    linarith only [u,mul_nonneg (mul_nonneg (q.center.sqrtSlope_nonneg q.volume k)
      q.constant) (norm_nonneg x)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left v f.nonneg).trans s)
    (norm_nonneg _)

theorem blend_lower (q : Family G α c M V k R L Q) (s : Small V α c M k L R)
    (hx : x ∈ ball 0 R) (a : DifferentiableAt ℝ (chart Q) x) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (v : I → ℝ) :
    ‖v‖ ≤ 2*rootCost V α c M k * ‖blend (CFC.sqrt (Q x)) (jacD (chart Q) x) t *ᵥ v‖ := by
  have u := blend_frozen (frozen_at q s (ball_subset_closedBall hx)) (q.frozen s) ht
  have d := ((linear (CFC.sqrt (Q x))).hasFDerivAt.const_smul (1-t)).add
    (a.hasFDerivAt.const_smul t)
  have h := derivative_lower (closedBall_mem_nhds_of_mem hx)
    (fun _ hy _ hz => u.inverse_bound hy hz) d v
  rw [blend,add_mulVec,smul_mulVec,smul_mulVec,← linear_apply (jacD _ _),jacD_linear]
  exact h

theorem unit_of_lower (h : ∀ v, ‖v‖ ≤ C*‖P *ᵥ v‖) : P.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  have w := h (x-y)
  rw [mulVec_sub,e,sub_self,norm_zero,mul_zero] at w
  exact sub_eq_zero.mp (norm_le_zero_iff.mp w)

end KSVacuum.Perturbed.Variance.Roots

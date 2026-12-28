import KSVacuum.QuadraticMap

/-!
# Inverse square-root coordinates and the size of the image
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open Metric
variable {R : ℝ} {F : (I → ℝ) → (I → ℝ)} {x y z : I → ℝ}
open scoped MatrixOrder
variable {Q : (I → ℝ) → Mat I}

theorem sqrt_unit (p : H.PosDef) : IsUnit (CFC.sqrt H).det := by
  have u : CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 := by
    rw [root_inverse p,sqrt_eval p,mul_eval]
    apply Eq.trans _ (one_eval p.isHermitian)
    exact agree _ fun i => mul_inv_cancel₀ (sqrt_pos.mpr (p.eigenvalues_pos i)).ne'
  exact isUnit_iff_ne_zero.mpr (det_ne_zero_of_right_inverse u)

theorem chart_zero (Q : (I → ℝ) → Mat I) : chart Q 0 = 0 := by rw [chart,mulVec_zero]

def Small (V α c M : ℝ) (k : ℕ) (L R : ℝ) :=
  rootCost V α c M k * (2*sqrtSlope V α c M k*L*R) ≤ 1/2

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem frozen (hs : Small V α c M k L R) :
    Frozen (chart Q) (CFC.sqrt (Q 0)) R (rootCost V α c M k) := by
  have n := h.center.rootCost_nonneg h.volume k
  have p := h.definite (mem_closedBall_self h.radius)
  refine ⟨n,sqrt_unit p,(h.center.inverse_sqrt p.isHermitian h.geometry h.volume).1.norm
    (half_pos h.center.range.1).le n,fun x hx y hy => ?_⟩
  apply (mul_le_mul_of_nonneg_left (h.distortion hx hy) n).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem inverse (hs : Small V α c M k L R) :
    Set.InjOn (chart Q) (closedBall 0 R) ∧
    (∀ z : I → ℝ, 2*rootCost V α c M k*‖z‖ ≤ R →
      ∃! x, x ∈ closedBall 0 R ∧ chart Q x = z) ∧
    ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R,
      ‖x-y‖ ≤ 2*rootCost V α c M k*‖chart Q x-chart Q y‖ := by
  have a := h.frozen hs
  exact ⟨a.injective,fun z hz => a.image h.radius (by rwa [chart_zero,zero_sub,norm_neg]),
    fun _ hx _ hy => a.inverse_bound hx hy⟩

theorem mass (hx : x ∈ closedBall 0 R) :
    (∑ i, (chart Q x i)^2) = ∑ i, x i * act (Q x) x i := by
  have p := h.definite hx
  let B := CFC.sqrt (Q x)
  have s : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q x))).isHermitian
  have a : Bᵀ * B = Q x := by
    rw [← conjTranspose_eq_transpose_of_trivial,s.eq]
    exact CFC.sqrt_mul_sqrt_self _ p.posSemidef.nonneg
  change (∑ i, ((B *ᵥ x) i)^2) = x ⬝ᵥ (Q x *ᵥ x)
  conv_rhs => rw [← a,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [dotProduct,sq]

end Family
end KSVacuum.Hessian

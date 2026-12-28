import KSVacuum.HessianStability

/-!
# A varying positive square root on a product cube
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

omit [DecidableEq I] in
theorem Grid.at_zero (G : Grid I) (h : Schur H L) : G.Bound 0 L H := by
  exact ⟨fun i => by simpa using h.row i,fun j => by simpa using h.col j⟩

structure Family (G : Grid I) (α c M V : ℝ) (k : ℕ) (R L : ℝ)
    (Q : (I → ℝ) → Mat I) : Prop where
  radius : 0 ≤ R
  volume : 0 ≤ V
  constant : 0 ≤ L
  geometry : G.Growth V k
  control : ∀ x ∈ closedBall 0 R, Localized G α c M (Q x)
  symmetry : ∀ x ∈ closedBall 0 R, (Q x).IsHermitian
  lipschitz : ∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R,
    Schur (Q x - Q y) (L * ‖x-y‖)

def chart (Q : (I → ℝ) → Mat I) (x : I → ℝ) := CFC.sqrt (Q x) *ᵥ x

namespace Family
variable (h : Family G α c M V k R L Q)
include h

omit [DecidableEq I] in
theorem center : Localized G α c M (Q 0) :=
  h.control _ (mem_closedBall_self h.radius)

omit [DecidableEq I] in
theorem definite (hx : x ∈ closedBall 0 R) : (Q x).PosDef :=
  posdef (h.control x hx).positive (h.control x hx).gap (h.symmetry x hx)

theorem change (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) (z : I → ℝ) :
    ‖(CFC.sqrt (Q x) - CFC.sqrt (Q y)) *ᵥ z‖ ≤
      sqrtSlope V α c M k * (L * ‖x-y‖) * ‖z‖ := by
  have e := mul_nonneg h.constant (norm_nonneg (x-y))
  have p : Pair G α c M 0 V (L * ‖x-y‖) k (Q x) (Q y) :=
    ⟨h.control x hx,h.control y hy,h.symmetry x hx,h.symmetry y hy,h.geometry,h.volume,
      le_rfl,(half_pos h.center.range.1).le,e,G.at_zero (h.lipschitz x hx y hy)⟩
  exact p.sqrt.1.norm le_rfl (mul_nonneg (h.center.sqrtSlope_nonneg h.volume k) e) z

theorem distortion (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) :
    ‖chart Q x - chart Q y - CFC.sqrt (Q 0) *ᵥ (x-y)‖ ≤
      2*sqrtSlope V α c M k*L*R * ‖x-y‖ := by
  have a : chart Q x - chart Q y - CFC.sqrt (Q 0) *ᵥ (x-y) =
      (CFC.sqrt (Q x) - CFC.sqrt (Q y)) *ᵥ x +
      (CFC.sqrt (Q y) - CFC.sqrt (Q 0)) *ᵥ (x-y) := by
    simp only [sub_mulVec,mulVec_sub,chart]
    abel
  rw [a]
  have u := h.change hy (mem_closedBall_self h.radius) (x-y)
  rw [sub_zero] at u
  have X : ‖x‖ ≤ R := by simpa [mem_closedBall] using hx
  have Y : ‖y‖ ≤ R := by simpa [mem_closedBall] using hy
  have c₁ := h.center.sqrtSlope_nonneg h.volume k
  have c₂ := h.constant
  apply (norm_add_le _ _).trans
  apply (add_le_add (h.change hx hy x) u).trans
  have j := mul_le_mul_of_nonneg_left X (show 0 ≤ sqrtSlope V α c M k * L * ‖x-y‖ by positivity)
  have p := mul_le_mul_of_nonneg_left Y (show 0 ≤ sqrtSlope V α c M k * L * ‖x-y‖ by positivity)
  linarith only [j,p]

end Family
end KSVacuum.Hessian

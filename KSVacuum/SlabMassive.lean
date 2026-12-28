import KSVacuum.SlabAdjointWeight

/-!
# The massive Laplacian as a coercive form
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {u : Weight E} {v : Weight F} {D : E →ₗ[ℂ] F} {ε : ℝ}
variable {a H : ℝ}

def massive (D : E →ₗ[ℂ] F) (a : ℝ) (x y : E) :=
  ⟪D x,D y⟫_ℂ + ((a:ℂ)^2 * ⟪x,y⟫_ℂ)

def massNorm (D : E →ₗ[ℂ] F) (a : ℝ) (x : E) :=
  √(‖D x‖^2 + (a*‖x‖)^2)

theorem massNorm_nonneg (D : E →ₗ[ℂ] F) (a : ℝ) (x : E) : 0 ≤ massNorm D a x := sqrt_nonneg _

theorem massNorm_sq (D : E →ₗ[ℂ] F) (a : ℝ) (x : E) :
    massNorm D a x ^ 2 = ‖D x‖^2 + (a*‖x‖)^2 := sq_sqrt (by positivity)

theorem massNorm_grad (D : E →ₗ[ℂ] F) (a : ℝ) (x : E) : ‖D x‖ ≤ massNorm D a x :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem massNorm_value (D : E →ₗ[ℂ] F) (hH : 0 ≤ H) (h : 1 ≤ H*a) (x : E) :
    ‖x‖ ≤ H*massNorm D a x := by
  apply (le_mul_of_one_le_left (norm_nonneg _) h).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le
    (le_add_of_nonneg_left (sq_nonneg _))) hH

theorem massive_self (D : E →ₗ[ℂ] F) (a : ℝ) (x : E) :
    massive D a x x = ((massNorm D a x ^ 2 : ℝ) : ℂ) := by
  rw [massive,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,massNorm_sq]
  push_cast
  rw [mul_pow]
  rfl

theorem massive_norm (D : E →ₗ[ℂ] F) (a : ℝ) (x : E) :
    ‖massive D a x x‖ = massNorm D a x ^ 2 := by
  rw [massive_self, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem massive_le (D : E →ₗ[ℂ] F) (a : ℝ) (x y : E) :
    ‖massive D a x y‖ ≤ massNorm D a x * massNorm D a y := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply (add_le_add (norm_inner_le_norm _ _)
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (sq_nonneg a))).trans
  apply le_of_sq_le_sq _ (mul_nonneg (massNorm_nonneg ..) (massNorm_nonneg ..))
  rw [mul_pow,massNorm_sq,massNorm_sq]
  nlinarith only [sq_nonneg (a*(‖D x‖*‖y‖-‖D y‖*‖x‖))]

end KSVacuum.Uneven.Slab

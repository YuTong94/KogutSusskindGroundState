import KSVacuum.WeakGaussianPairing

/-!
# The real Hessian image law for every orthogonal closure
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

open Uneven.Slab.Elliptic.Exhaustion
open Energy.Flow
variable {k : ℕ} {L : Type} {g f : Uneven.AxisMap k}
  {c γ C R A W : ℝ} {D : Responses g f c}
  {roots : L → Energy.Lattice} {U : Index → I × ℤ → ℝ}

open Matrix
variable [Fintype I] [Fintype L] [Fintype J] [DecidableEq J] {T : ℕ}

/-- No restriction on the twist or number of cells is needed. Each
occurrence in a quadratic form is moved to its own lift of the row. -/
theorem Stencil.image (u : Stencil roots U A R) (s : Assignment D γ C W) (p : 0 < γ)
    (h : 0 < T) (O : Rotation J) (z : Space I T × J → ℝ) :
    z ⬝ᵥ spatial T O (kernel D roots U) *ᵥ z =
    2 * ∑ j : Fin T, ∑ v, ∑ a,
      D.value (roots v) (field U (continuation h O z) j.val a) := by
  have d := u.control s p
  rw [kernel,occurrence_image h O z d (rate_pos p).le,mul_sum]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm,mul_sum]
  exact sum_congr rfl fun a _ =>
    sum_roots s p _ j.val a (u.field_bounded h O z j.val a)
      (occurrence_sum h O z d (rate_pos p).le j.val a)

end Cells

end KSVacuum.Weak.Gaussian

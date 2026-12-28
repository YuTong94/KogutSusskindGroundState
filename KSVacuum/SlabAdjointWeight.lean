import KSVacuum.SlabWeight
import KSVacuum.PenaltyPairings

/-!
# Norm and dual bounds on weighted first differences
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

theorem paired_changes {x y x' y' : E} {A B : ℝ} (h : 0 ≤ ε) (h' : ε ≤ 1)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (ex : ‖x'-x‖ ≤ ε*A) (ey : ‖y'-y‖ ≤ ε*B) :
    ‖⟪x',y'⟫_ℂ - ⟪x,y⟫_ℂ‖ ≤ 3*ε*A*B := by
  have a := (norm_nonneg _).trans hx
  have b := (norm_nonneg _).trans hy
  have e : ‖y‖ + ‖y'-y‖ ≤ 2*B := by
    linarith only [hy,ey,mul_le_mul_of_nonneg_right h' b]
  apply pairing_error.trans
  apply (add_le_add (mul_le_mul ex e (by positivity) (by positivity))
    (mul_le_mul hx ey (by positivity) a)).trans_eq
  ring

theorem Both.flip (h : Both u v D ε) : Both u.flip v.flip D ε := ⟨h.2,h.1⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem Changes.adj (h : Changes u v D ε) (he : 0 ≤ ε) :
    Changes v.flip u.flip (adjoint D) ε := by
  intro z
  let d := conjugated v.flip u.flip (adjoint D) z - adjoint D z
  apply cancel_square (mul_nonneg he (norm_nonneg _))
  change ‖d‖^2 ≤ ‖d‖ * (ε * ‖z‖)
  have e : ⟪d,d⟫_ℂ = ⟪conjugated u v D d - D d,z⟫_ℂ := by
    conv_lhs => rhs; unfold d
    rw [inner_sub_right]
    conv_rhs => rw [inner_sub_left]
    change ⟪d,u.flip.up (adjoint D (v.up z))⟫_ℂ - _ = ⟪v.up (D (u.down d)),z⟫_ℂ - _
    rw [← u.flip.move,adjoint_inner_right, adjoint_inner_right,v.move]
    rfl
  rw [← norm_self, e]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (h d)
    (norm_nonneg _)).trans_eq (by ring))

theorem Both.adj (h : Both u v D ε) (he : 0 ≤ ε) : Both v u (adjoint D) ε :=
  ⟨h.2.adj he,h.1.adj he⟩

end KSVacuum.Uneven.Slab

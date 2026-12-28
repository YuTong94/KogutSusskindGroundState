import KSVacuum.SlabSpaces

/-!
# Two-sided estimates for conjugation by spatial weights
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

structure Weight (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  up : E →ₗ[ℂ] E
  down : E →ₗ[ℂ] E
  up_down : ∀ x, up (down x) = x
  down_up : ∀ x, down (up x) = x
  dual : ∀ x y, ⟪up x,down y⟫_ℂ = ⟪x,y⟫_ℂ

namespace Weight
variable (w : Weight E)

def flip : Weight E where
  up := w.down
  down := w.up
  up_down := w.down_up
  down_up := w.up_down
  dual x y := by rw [← inner_conj_symm, w.dual, inner_conj_symm]

theorem move (x y : E) : ⟪w.up x,y⟫_ℂ = ⟪x,w.up y⟫_ℂ := by
  have h := w.dual x (w.up y)
  rwa [w.down_up] at h

end Weight

variable {u : Weight E} {v : Weight F} {D : E →ₗ[ℂ] F} {ε : ℝ}

def conjugated (u : Weight E) (v : Weight F) (D : E →ₗ[ℂ] F) :=
  v.up.comp (D.comp u.down)

def Changes (u : Weight E) (v : Weight F) (D : E →ₗ[ℂ] F) (ε : ℝ) :=
  ∀ x, ‖conjugated u v D x - D x‖ ≤ ε * ‖x‖

def Both (u : Weight E) (v : Weight F) (D : E →ₗ[ℂ] F) (ε : ℝ) :=
  Changes u v D ε ∧ Changes u.flip v.flip D ε

theorem inner_conjugated (D : E →ₗ[ℂ] F) (x y : E) :
    ⟪D (u.up x),D (u.down y)⟫_ℂ =
    ⟪conjugated u.flip v.flip D x,conjugated u v D y⟫_ℂ :=
  (v.flip.dual _ _).symm

theorem pairing_error {x y x' y' : E} :
    ‖⟪x',y'⟫_ℂ - ⟪x,y⟫_ℂ‖ ≤
      ‖x'-x‖ * (‖y‖ + ‖y'-y‖) + ‖x‖ * ‖y'-y‖ := by
  have a : ‖y'‖ ≤ ‖y‖ + ‖y'-y‖ := by simpa using norm_add_le y (y'-y)
  rw [show ⟪x',y'⟫_ℂ - ⟪x,y⟫_ℂ = ⟪x'-x,y'⟫_ℂ + ⟪x,y'-y⟫_ℂ by
    rw [inner_sub_right, inner_sub_left]; abel]
  exact (norm_add_le ..).trans (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left a (norm_nonneg _))) (norm_inner_le_norm _ _))

end KSVacuum.Uneven.Slab

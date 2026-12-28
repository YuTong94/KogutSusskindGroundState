import KSVacuum.SlabMassive

/-!
# Perturbation of a massive inverse in its own energy norm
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

def Solves (D : E →ₗ[ℂ] F) (a : ℝ) (R : E →ₗ[ℂ] E) :=
  ∀ x y, massive D a x (R y) = ⟪x,y⟫_ℂ

variable {R : E →ₗ[ℂ] E}

theorem Solves.swap (s : Solves D a R) (x y : E) :
    massive D a (R x) y = ⟪x,y⟫_ℂ := by
  have k := congrArg conj (s y x)
  simpa [massive,inner_conj_symm] using k

theorem Solves.tempered (s : Solves D a R) (u : Weight E) (x y : E) :
    massive D a (u.up x) (u.down (conjugated u u R y)) = ⟪x,y⟫_ℂ := by
  rw [conjugated,comp_apply,comp_apply,u.down_up,s _ _,u.dual]

variable (h : Both u v D ε) (he : 0 ≤ ε) (hH : 0 ≤ H) (ha : 1 ≤ H*a)
  (hs : 6*(ε*H) ≤ 1)
include h he hH ha hs

theorem massive_change (x y : E) :
    ‖massive D a (u.up x) (u.down y) - massive D a x y‖ ≤
      3*(ε*H) * massNorm D a x * massNorm D a y := by
  rw [massive, massive, u.dual, add_sub_add_right_eq_sub, inner_conjugated (v := v)]
  apply paired_changes (mul_nonneg he hH) (by linarith) (massNorm_grad ..) (massNorm_grad ..)
  · rw [mul_assoc]
    exact (h.2 x).trans (mul_le_mul_of_nonneg_left (massNorm_value D hH ha x) he)
  · rw [mul_assoc]
    exact (h.1 y).trans (mul_le_mul_of_nonneg_left (massNorm_value D hH ha y) he)

theorem inverse_change (s : Solves D a R) (x y : E) :
    ‖massive D a x (conjugated u u R y) - massive D a x (R y)‖ ≤
      3*(ε*H) * massNorm D a x * massNorm D a (conjugated u u R y) := by
  rw [norm_sub_rev, s x y, ← s.tempered u x y]
  exact massive_change h he hH ha hs _ _

theorem inverse_graph (s : Solves D a R) (y : E) :
    massNorm D a (conjugated u u R y) ≤ 2 * massNorm D a (R y) := by
  let z := conjugated u u R y
  have k : massNorm D a z ^ 2 ≤ 3*(ε*H) * massNorm D a z * massNorm D a z + massNorm D a z * massNorm D a (R y) := by
    rw [← massive_norm]
    exact (norm_le_norm_sub_add (massive D a z z) (massive D a z (R y))).trans
      (add_le_add (inverse_change h he hH ha hs s z y) (massive_le _ _ _ _))
  apply cancel_square (mul_nonneg (by norm_num) (massNorm_nonneg ..))
  change massNorm D a z ^ 2 ≤ massNorm D a z * (2 * massNorm D a (R y))
  linarith only [k, mul_le_mul_of_nonneg_right hs (sq_nonneg (massNorm D a z))]

theorem resolvent_change (s : Solves D a R) (x y : E) :
    ‖⟪x,conjugated u u R y⟫_ℂ - ⟪x,R y⟫_ℂ‖ ≤
      6*(ε*H) * massNorm D a (R x) * massNorm D a (R y) := by
  rw [← s.swap, ← s.swap x (R y)]
  apply (inverse_change h he hH ha hs s (R x) y).trans
  apply (mul_le_mul_of_nonneg_left (inverse_graph h he hH ha hs s y)
    (mul_nonneg (by positivity) (massNorm_nonneg ..))).trans_eq
  ring

end KSVacuum.Uneven.Slab

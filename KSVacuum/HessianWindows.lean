import KSVacuum.HessianTents

/-!
# A square partition with variation bounded by distance squared
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable {R : ℝ} {w : J → I → ℝ}

namespace Grid

def windows (G : Grid I) (R : ℝ) := normalize (G.tent R)

theorem square (G : Grid I) (hR : 0 < R) (i : I) : mass (G.windows R) i = 1 :=
  normalized (G.tent_mass hR i)

theorem support (G : Grid I) (R : ℝ) (u i : I) (e : R ≤ G.d u i) : G.windows R u i = 0 := by
  simp [windows,normalize,tent,max_eq_right (sub_nonpos.mpr e)]

theorem Doubling.summand (e : G.Doubling R C) (hR : 0 < R) (hc : 0 ≤ C) (i : I) :
    G.count R i ≤ (4*C/R^2)*mass (G.tent R) i := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have u := mul_le_mul_of_nonneg_right (e i) (sq_nonneg R)
  linarith only [u,mul_le_mul_of_nonneg_left (G.tent_floor hR i) hc]

theorem Doubling.smooth (e : G.Doubling R C) (hR : 0 < R) (hc : 0 ≤ C) (i j : I) :
    variation (G.windows R) i j ≤ (8*C/R^2) * G.d i j ^ 2 := by
  have t := G.tent_mass hR
  have l := add_le_add (e.summand hR hc i) (e.summand hR hc j)
  rw [← mul_add] at l
  apply le_of_mul_le_mul_left _ (add_pos (t i) (t j))
  apply (normalized_variation (G.tent_pos R) t i j).trans
  apply (mul_le_mul_of_nonneg_left ((G.tent_cost R i j).trans
    (mul_le_mul_of_nonneg_right l (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

end Grid
end KSVacuum.Hessian

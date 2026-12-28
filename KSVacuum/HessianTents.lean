import KSVacuum.WindowSquares

/-!
# Linear tents on a finite grid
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

def tent (G : Grid I) (R : ℝ) (u i : I) := max (R-G.d u i) 0

def ball (G : Grid I) (R : ℝ) (i : I) := univ.filter (fun u => G.d u i < R)

def count (G : Grid I) (R : ℝ) (i : I) : ℝ := (G.ball R i).card

def Doubling (G : Grid I) (R C : ℝ) := ∀ i, G.count R i ≤ C * G.count (R/2) i

omit [Fintype I] in
theorem tent_pos (G : Grid I) (R : ℝ) (u i : I) : 0 ≤ G.tent R u i := le_max_right _ _

omit [Fintype I] in
theorem tent_lip (G : Grid I) (R : ℝ) (u i j : I) :
    (G.tent R u i - G.tent R u j)^2 ≤ G.d i j ^ 2 := by
  have e := abs_max_sub_max_le_abs (R-G.d u i) (R-G.d u j) 0
  rw [sub_sub_sub_cancel_left,abs_sub_comm (G.d u j)] at e
  exact sq_le_sq.mpr ((e.trans (G.lip u i j)).trans (le_abs_self _))

theorem tent_mass (G : Grid I) (hR : 0 < R) (i : I) : 0 < mass (G.tent R) i := by
  apply sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨i,mem_univ _,?_⟩
  rw [tent,G.zero,sub_zero,max_eq_left hR.le]
  positivity

theorem tent_floor (G : Grid I) (hR : 0 < R) (i : I) :
    G.count (R/2) i * (R/2)^2 ≤ mass (G.tent R) i := by
  unfold count mass
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (G.ball (R/2) i))
    (fun j _ _ => sq_nonneg _))
  refine sum_le_sum fun j hj => ?_
  have e : G.d j i < R/2 := (mem_filter.mp hj).2
  exact pow_le_pow_left₀ (by positivity) ((by linarith : R/2 ≤ R-G.d j i).trans
    (le_max_left _ _)) _

theorem tent_cost (G : Grid I) (R : ℝ) (i j : I) :
    variation (G.tent R) i j ≤ (G.count R i + G.count R j) * G.d i j ^ 2 := by
  unfold count ball variation
  rw [add_mul,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,sum_filter,sum_filter,
    ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  by_cases e : G.d u i < R
  · rw [ite_eq_left e]
    exact (G.tent_lip R u i j).trans (le_add_of_nonneg_right (by split <;> positivity))
  rw [ite_eq_right e,zero_add]
  by_cases f : G.d u j < R
  · rw [ite_eq_left f]; exact G.tent_lip R u i j
  simp [f,tent,max_eq_right (sub_nonpos.mpr (le_of_not_gt e)),
    max_eq_right (sub_nonpos.mpr (le_of_not_gt f))]

end Grid
end KSVacuum.Hessian

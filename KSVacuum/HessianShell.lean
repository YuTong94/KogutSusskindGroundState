import KSVacuum.HessianProduct

/-!
# Polynomial shell growth converts entry decay to weighted sums
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}

def price (V η : ℝ) (k : ℕ) := V * Local.cost (η/4) k * (1 - exp (-(η/4)))⁻¹

theorem price_nonneg (hv : 0 ≤ V) (he : 0 < η) (k : ℕ) : 0 ≤ price V η k := by
  have e := Local.cost_pos (show 0 < η/4 by positivity) k
  have t : 0 < 1 - exp (-(η/4)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold price
  positivity

theorem Grid.Growth.shell (g : G.Growth V k) (hV : 0 ≤ V) (he : 0 < η) (i : I) :
    ∑ j, exp (-(η/2)*G.d i j) ≤ price V η k := by
  have h : 0 < η/4 := by positivity
  have u := Local.cost_pos h k
  apply Local.radial_sum _ (G.dist i) _ (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith)) (by positivity)
  intro m
  let s := univ.filter (fun j => G.dist i j = m)
  have e : ∑ j ∈ s, exp (-(η/2)*G.d i j) = (s.card:ℝ) * exp (-(η/2)*m) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun j hj => ?_
    rw [Grid.d,(mem_filter.mp hj).2]
  rw [e]
  apply (mul_le_mul_of_nonneg_right (g i m) (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Local.polynomial h k (Nat.cast_nonneg m)) hV)
    (exp_pos _).le).trans_eq
  rw [← mul_assoc, mul_assoc (V * _),← exp_add,← exp_natCast_mul]
  ring_nf

theorem Grid.Growth.rows (g : G.Growth V k) (hV : 0 ≤ V) (he : 0 < η)
    (hl : 0 ≤ L) (h : ∀ i j, |H i j| ≤ L * exp (-η*G.d i j)) :
    G.Rows (η/2) (L * price V η k) H := by
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.shell hV he i) hl)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  apply (mul_le_mul_of_nonneg_left (h i j) (exp_pos _).le).trans_eq
  rw [mul_left_comm,← exp_add]
  ring_nf

theorem Grid.Growth.bound (g : G.Growth V k) (hV : 0 ≤ V) (he : 0 < η)
    (hl : 0 ≤ L) (h : ∀ i j, |H i j| ≤ L * exp (-η*G.d i j)) :
    G.Bound (η/2) (L * price V η k) H := by
  refine ⟨g.rows hV he hl h,g.rows hV he hl (fun i j => ?_)⟩
  rw [transpose_apply,G.flip i]
  exact h _ _

end KSVacuum.Hessian

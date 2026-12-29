import KSVacuum.HessianChartDiameter

/-!
# An exponential majorant for summation with an arbitrary pinned label
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}

def pins (a : Fin r) (i : I) := univ.filter (fun j : Fin r → I => j a = i)

omit [Fintype I] in
theorem factor (a : Fin r) (p : 0 < α) :
    exp (-α * diameter G j) ≤ ∏ b, exp (-(α/r) * G.d (j a) (j b)) := by
  rw [← Real.exp_sum,Real.exp_le_exp]
  have hr : 0 < (r:ℝ) := by exact_mod_cast (Nat.zero_le a.val).trans_lt a.isLt
  have z : -(α/r) ≤ 0 := by exact neg_nonpos.mpr (by positivity)
  calc
    _ = ∑ _ : Fin r, -(α/r) * diameter G j := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    _ ≤ _ := sum_le_sum fun b _ => mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (within G j a b)) z

def pinCost (r : ℕ) (V α : ℝ) (s : ℕ) := price V (2 * (α/r)) s ^ r

theorem pinned (g : G.Growth V s) (hv : 0 ≤ V) (p : 0 < α) (a : Fin r) (i : I) :
    ∑ j ∈ pins a i, exp (-α*diameter G j) ≤ pinCost r V α s := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast (Nat.zero_le a.val).trans_lt a.isLt
  have h := g.shell hv (show 0 < 2*(α/r) by positivity) i
  rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at h
  let F := fun (_ : Fin r) (k : I) => exp (-(α/r)*G.d i k)
  calc
    _ ≤ ∑ j ∈ pins a i, ∏ b, F b (j b) := by
      apply sum_le_sum
      intro j hj
      have e : j a = i := by simpa only [pins,mem_filter,mem_univ,true_and] using hj
      have t := factor G j a p
      rw [e] at t
      exact t
    _ ≤ ∑ j : Fin r → I, ∏ b, F b (j b) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le)
    _ = ∏ b, ∑ k, F b k := (Fintype.prod_sum (κ := fun _ : Fin r => I) F).symm
    _ ≤ _ := by
      simp only [F,prod_const,card_univ,Fintype.card_fin]
      exact pow_le_pow_left₀ (by positivity) h _

end KSVacuum.Hessian.Coordinates

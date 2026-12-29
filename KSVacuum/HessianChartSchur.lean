import KSVacuum.HessianChartVariation

/-!
# Weighted Hessian bounds and Schur estimates for varying Hessians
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
variable {y : I → ℝ} {h : (I → ℝ) → ℝ}

omit [Fintype I] in
theorem pair_le (i b : I) : G.dist i b ≤ diameter G ![b,i] :=
  within G ![b,i] 1 0

theorem unweight {G : Grid I} {M : Mat I} (p : 0 ≤ α) (u : G.Bound α B M) :
    Schur M B := by
  have e := u.lower p
  have t := e.schur
  simpa only [zero_mul,exp_zero,one_mul] using t

theorem to_matrix (p : 0 < α) (b : 0 ≤ B) (i k : I)
    (u : |entry f x ![k,i]| ≤ envelope G α B ![k,i]) :
    |matrix f x i k| ≤ B * exp (-(4*α)*G.d i k) := by
  rw [← pair]
  apply u.trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.cast_le.mpr (pair_le G i k)) (by linarith))) b

theorem hessian (g : G.Growth V s) (hv : 0 ≤ V) (p : 0 < α) (b : 0 ≤ B)
    (u : ∀ j : Fin 2 → I, |entry f x j| ≤ envelope G α B j) :
    G.Bound (2*α) (B * price V (4*α) s) (matrix f x) := by
  rw [show 2*α = 4*α/2 by ring]
  exact g.bound hv (by positivity) b fun i k => to_matrix G p b i k (u _)

def lipschitzCost (V α B : ℝ) (s : ℕ) := B * price V (4*α) s * price V (2*α) s

theorem lipschitz {S : Set (I → ℝ)} (g : G.Growth V s) (hv : 0 ≤ V) (p : 0 < α)
    (b : 0 ≤ B) (c : Convex ℝ S) (h : ∀ x ∈ S, ContDiffAt ℝ (↑(3 : ℕ)) f x)
    (e : ∀ x ∈ S, ∀ k : Fin 3 → I, |entry f x k| ≤ envelope G α B k)
    (hx : x ∈ S) (hy : y ∈ S) :
    G.Bound α (lipschitzCost V α B s * ‖x-y‖) (matrix f x - matrix f y) := by
  have q := price_nonneg hv (show 0 < 4*α by positivity) s
  let C := B * price V (4*α) s * ‖x-y‖
  have lc : 0 ≤ C := by unfold C; positivity
  have t (i k : I) : |(matrix f x - matrix f y) i k| ≤ C * exp (-(2*α)*G.d i k) := by
    rw [Matrix.sub_apply,← pair,← pair]
    refine (component_variation G ![k,i] g hv p b c h e hx hy).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (pair_le G i k)) (by linarith))) lc
  have z := g.bound hv (show 0 < 2*α by positivity) lc t
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show C * price V (2*α) s = lipschitzCost V α B s * ‖x-y‖ by unfold C lipschitzCost; ring] at z
  exact z

end KSVacuum.Hessian.Coordinates

import KSVacuum.HessianSplit

/-!
# Localization costs order R⁻² uniformly in the number of cells
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable {R : ℝ} {w : J → I → ℝ}

theorem dominated (h : Schur H M) (ha : 0 ≤ a)
    (e : ∀ i j, |K i j| ≤ a*|H i j|) : Schur K (a*M) := by
  constructor
  · intro i
    apply (sum_le_sum fun j _ => e i j).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row i) ha
  intro j
  apply (sum_le_sum fun i _ => e i j).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.col j) ha

def penalty (C R α : ℝ) := 4*C/R^2 * Local.cost α 2

theorem Grid.Doubling.schur (e : G.Doubling R C) (hR : 0 < R) (hc : 0 ≤ C)
    (l : G.Bound α M H) (ha : 0 < α) :
    Schur (correction (G.windows R) H) (penalty C R α * M) := by
  apply dominated (H:=Matrix.of fun i j => exp (α*G.d i j)*H i j) l.schur
  · exact mul_nonneg (by positivity) (Local.cost_pos ha 2).le
  intro i j
  have p : 0 ≤ variation (G.windows R) i j := sum_nonneg fun _ _ => sq_nonneg _
  simp only [correction,Matrix.of_apply,abs_mul,abs_of_pos (exp_pos _),
    abs_of_nonneg (div_nonneg p (by norm_num : (0:ℝ) ≤ 2)),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have y := G.nonneg i j
  have z : G.d i j ^ 2 ≤ Local.cost α 2 * exp (α*G.d i j) :=
    le_trans (by nlinarith) (Local.polynomial ha 2 y)
  apply (div_le_div_of_nonneg_right ((e.smooth hR hc i j).trans
    (mul_le_mul_of_nonneg_left z (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  unfold penalty
  ring

def Grid.WindowGap (G : Grid I) (R c : ℝ) (H : Mat I) :=
  ∀ (u : I) (x : I → ℝ), (∀ i, R ≤ G.d u i → x i = 0) →
    c * ∑ i, x i ^ 2 ≤ ∑ i, x i * act H x i

theorem Grid.WindowGap.lower (h : G.WindowGap R c H) (e : G.Doubling R C)
    (hR : 0 < R) (hc : 0 ≤ C) (l : G.Bound α M H) (ha : 0 < α) :
    Lower H (c-penalty C R α * M) := by
  apply local_to_global (G.square hR) _ (e.schur hR hc l ha)
  intro u x
  apply h
  intro i hi
  rw [mask,G.support R u i hi,zero_mul]

end KSVacuum.Hessian

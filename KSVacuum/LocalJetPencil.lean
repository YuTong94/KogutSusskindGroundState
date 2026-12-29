import KSVacuum.LocalJetRadial

/-!
# Bounds for the normalized pencils used in both resolvent paths
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
variable {H K : (I → ℝ) → Mat I} {u v : I → ℝ}

namespace MatrixTest

theorem congr (a : MatrixTest G α n B x H) (e : K =ᶠ[𝓝 x] H) :
    MatrixTest G α n B x K :=
  fun i j => (a i j).congr (e.mono fun _ h => congrArg (fun P : Mat I => P i j) h)

theorem add (a : MatrixTest G α n B x H) (d : MatrixTest G α n C x K) :
    MatrixTest G α n (B+C) x (fun y => H y + K y) := by
  intro i j
  rw [add_mul]
  exact (a i j).add (d i j)

theorem scale (a : MatrixTest G α n B x H) (z : ℝ) :
    MatrixTest G α n (|z| * B) x (fun y => z • H y) := by
  intro i j
  rw [mul_assoc]
  exact (a i j).scale z

variable [DecidableEq I]

theorem unit (G : Grid I) (α : ℝ) (n : ℕ) (x : I → ℝ) :
    MatrixTest G α n 1 x (fun _ => 1) := by
  intro i j
  apply Test.constant _ fun k => (attenuate_pos G α i k).le
  by_cases e : i = j
  · subst j
    simp [attenuate_self]
  simp only [Matrix.one_apply_ne e,abs_zero,one_mul]
  exact (attenuate_pos G α ..).le

theorem pencil_test {a b : ℝ} (h : MatrixTest G α n B x H)
    (e : 0 ≤ B) (l : |a| ≤ 1) (m : |b| ≤ 1) :
    MatrixTest G α n (B+1) x (fun y => pencil (H y) a b) := by
  have t := (h.scale a).add ((unit G α n x).scale b)
  exact t.weaken (by positivity) le_rfl le_rfl
    (add_le_add (mul_le_of_le_one_left e l) (mul_le_of_le_one_left zero_le_one m))

end MatrixTest

end KSVacuum.Hessian.Coordinates

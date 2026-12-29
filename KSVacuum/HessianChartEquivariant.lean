import KSVacuum.HessianChartCompare

/-!
# Covariance of the stationary point under local changes of coordinates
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
open Metric
variable {G : Grid I} {c M R L₀ : ℝ}

namespace Well
variable (t : Well G α c M V R L₀ s f) (q : Well G α c M V R L₀ s h)
include t

theorem least (b : x ∈ closedBall 0 R) : f (point R f) ≤ f x := by
  have pos := t.localized.gap
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos pos).le
    (sum_nonneg fun i _ => sq_nonneg _))).trans (t.basin.2.2.2.2.1 _ b)

theorem rigid (b : x ∈ closedBall 0 R) (u : f x ≤ f (point R f)) : x = point R f := by
  have a := (t.basin.2.2.2.2.1 _ b).trans u
  have d : ∑ i, (x i-point R f i)^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [a]) (half_pos t.localized.gap)
  funext i
  have e : (x i-point R f i)^2 ≤ 0 :=
    (single_le_sum (f := fun j => (x j-point R f j)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans d
  nlinarith

include q in
theorem transform (S T : (I → ℝ) → (I → ℝ))
    (b : ∀ x, ‖x‖ ≤ R/2 → S x ∈ closedBall 0 R ∧ h (S x) = f x)
    (a : ∀ x, ‖x‖ ≤ R/2 → T x ∈ closedBall 0 R ∧ f (T x) = h x) :
    point R h = S (point R f) := by
  obtain ⟨i,e⟩ := b _ t.half
  obtain ⟨j,g⟩ := a _ q.half
  exact (q.rigid i (e.trans_le ((t.least j).trans_eq g))).symm

end Well

end KSVacuum.Hessian.Coordinates

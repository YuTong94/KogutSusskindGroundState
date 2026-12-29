import KSVacuum.VarianceRootMotionPath

/-!
# Exterior comparison for the principal square root and matrix logarithm
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)
variable [DecidableEq I] {c : ℝ}
  (u : Localized G γ c M H) (w : Localized G γ c M K) (s : H.PosDef) (t : K.PosDef)
  (h : RowMotion G α a S B H K) (e : α ≤ decay γ c M / 2)


def invRootChange (V γ c M B : ℝ) (d : ℕ) :=
  |2/π| * (pathChange V γ c M B d + pathChange V γ c M B d)

def squareChange (V γ c M B : ℝ) (d : ℕ) :=
  B * rootCost V γ c M d + M * invRootChange V γ c M B d

def logChange (V γ c M B : ℝ) (d : ℕ) :=
  B * bill V γ c M d + (M+1) * pathChange V γ c M B d

namespace RowMotion
include geo v p u w s t h e

theorem inverse_root :
    RowMotion G α a S (invRootChange V γ c M B d) (CFC.sqrt H)⁻¹ (CFC.sqrt K)⁻¹ := by
  have l := h.path p geo v u w s t e first_path (fun _ _ => le_rfl)
  have r := h.path p geo v u w s t e second_path (fun _ h => pow_le_one₀ h.1 h.2)
  rw [root_expansion s,root_expansion t]
  exact (l.add r).scale le_rfl

theorem square :
    RowMotion G α a S (squareChange V γ c M B d) (CFC.sqrt H) (CFC.sqrt K) := by
  have b := h.inverse_root p geo v u w s t e
  have m : α ≤ γ := by linarith [u.range.2,u.exponent]
  rw [root_product s,root_product t]
  exact h.product p (half_pos u.range.1) b (u.inverse_sqrt s.isHermitian geo v)
    (u.rootCost_nonneg v d) w.localize m w.size

theorem logarithm :
    RowMotion G α a S (logChange V γ c M B d) (cfc log H) (cfc log K) := by
  have b := h.path p geo v u w s t e Hessian.segment (fun _ h => h.2)
  have m : α ≤ γ := by linarith [u.range.2,u.exponent]
  have j := h.sub (unchanged (1 : Mat I))
  rw [add_zero] at j
  rw [log_product s,log_product t]
  exact j.product p (half_pos u.range.1) b (Hessian.segment.bound s u geo v)
    (u.bill_nonneg v d) (w.localize.sub (G.identity _)) m (add_nonneg w.size zero_le_one)

end RowMotion

end KSVacuum.Perturbed.Variance.Roots

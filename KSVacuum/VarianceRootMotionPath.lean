import KSVacuum.VarianceRootMotionIntegral
import KSVacuum.VarianceRootSpectral

/-!
# Exterior comparisons along the compact resolvent paths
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


def pathChange (V γ c M B : ℝ) (d : ℕ) :=
  bill V γ c M d * B * bill V γ c M d

include geo v u in
theorem path_rows {y z : ℝ} (u₀ : 0 ≤ y) (v₀ : 0 ≤ z) (y₀ : 1 ≤ y+z) :
    G.Bound (decay γ c M/2) (bill V γ c M d) (pencil H y z)⁻¹ :=
  geo.bound v u.range.1 (div_nonneg (by norm_num) (margin_pos u.gap).le)
    (u.uniform_entry u₀ v₀ y₀)

namespace RowMotion
include geo v p u w s t h e

theorem resolvent {y z : ℝ} (u₀ : 0 ≤ y) (v₀ : 0 ≤ z) (y₀ : 1 ≤ y+z) (y₁ : y ≤ 1) :
    RowMotion G α a S (pathChange V γ c M B d) (pencil H y z)⁻¹ (pencil K y z)⁻¹ := by
  have m : RowMotion G α a S B (pencil H y z) (pencil K y z) := by
    have d := (h.scale (t := y) (C := 1) (by rw [abs_of_nonneg u₀]; exact y₁)).add
      (unchanged (z • (1 : Mat I)))
    rwa [one_mul,add_zero] at d
  exact m.inverse p (half_pos u.range.1)
    (pencil_nonsingular s u₀ v₀ y₀) (pencil_nonsingular t u₀ v₀ y₀)
    (path_rows geo v u u₀ v₀ y₀) (path_rows geo v w u₀ v₀ y₀) e (u.bill_nonneg v d)

theorem path {f g : ℝ → ℝ} (j : Hessian.Path f g)
    (b : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ 1) :
    RowMotion G α a S (pathChange V γ c M B d)
      (s.isHermitian.cfc (Hessian.average f g)) (t.isHermitian.cfc (Hessian.average f g)) := by
  rw [j.eval s,j.eval t]
  apply integrate (j.regular s) (j.regular t)
  intro x hx
  obtain ⟨l,r,k⟩ := j.positive x hx
  exact h.resolvent p geo v u w s t e l r k (b x hx)

end RowMotion

end KSVacuum.Perturbed.Variance.Roots

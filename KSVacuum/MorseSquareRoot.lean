import KSVacuum.MorseResolvent

/-!
# Smooth principal matrix square roots via the two resolvent integrals
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {H : Mat I} {Q : D → Mat I} {x : D} {u : Set D} {r : ℕ∞}
  {f g : ℝ → ℝ}

variable (hu : IsOpen u) (hx : x ∈ u) (hp : ∀ z ∈ u, (Q z).PosDef)
  (hq : ∀ z ∈ u, ∀ i j, ContDiffAt ℝ r (fun y => Q y i j) z)
include hu hx hp hq

theorem inverse_root_smooth (i j : I) :
    ContDiffAt ℝ r (fun z => (CFC.sqrt (Q z))⁻¹ i j) x := by
  have v := first_path.smooth_integral hu hx hp hq (by fun_prop) (by fun_prop) i j
  have w := second_path.smooth_integral hu hx hp hq (by fun_prop) (by fun_prop) i j
  apply ((contDiffAt_const (c := (2/π:ℝ))).mul (v.add w)).congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hx] with z hz
  rw [root_expansion (hp z hz),first,second,first_path.eval (hp z hz),second_path.eval (hp z hz)]
  rfl

theorem principal_root_smooth (i j : I) :
    ContDiffAt ℝ r (fun z => CFC.sqrt (Q z) i j) x := by
  have h : ContDiffAt ℝ r (fun z => (Q z * (CFC.sqrt (Q z))⁻¹) i j) x := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun a _ => (hq x hx i a).mul (inverse_root_smooth hu hx hp hq a j)
  apply h.congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hx] with z hz
  exact congrArg (fun A : Mat I => A i j) (root_product (hp z hz))

end KSVacuum.Hessian

import KSVacuum.MorseSource

/-!
# Separating the two analytic bounds for the chart from the input interactions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Perturbed Perturbed.Radial
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid (I × Fin 3)} {Q : Space I → Mat (I × Fin 3)}
  {f E A W : Space I → ℝ}

namespace Coordinates
open Perturbed.Variance
variable {U : Fields (I × Fin 3)} {z D C : ℝ}
variable {ε B₀ C₀ D₀ : ℝ} {j : ℕ}

structure ChartBounds (G : Grid (I × Fin 3)) (ε C₀ D₀ R S : ℝ)
    (f : Space I → ℝ) : Prop where
  rate : 0 < ε
  inverseSize : 0 ≤ C₀
  logSize : 0 ≤ D₀
  inverse : ∀ x ∈ closedBall 0 (2*S), VectorTest G ε 8 C₀ x (inverseField R f)
  determinant : ∀ x ∈ ball 0 (R/2), Spatial G ε 8 D₀ x (forwardLog R f)

def innerCost (V ε B₀ C₀ D₀ : ℝ) (k : ℕ) :=
  scalarCost V ε (B₀+D₀) C₀ k 7

def inputRate (ε : ℝ) := scalarRate (scalarRate ε 7) 7

def inputCost (V ε B₀ C₀ D₀ S : ℝ) (k : ℕ) :=
  scalarCost V (scalarRate ε 7) (innerCost V ε B₀ C₀ D₀ k) (clipCost S 8) k 7

theorem input_rate_pos (e : 0 < ε) : 0 < inputRate ε := scalar_rate (scalar_rate e 7) 7

omit [DecidableEq I] in
theorem Spatial.shift {x : Space I → ℝ} {z u : Space I}
    (h : Spatial G ε 8 B₀ (u+z) x) :
    Spatial G ε 8 B₀ z (fun y => x (u+y)) := by
  refine ⟨h.smooth.comp (f := fun y => u+y) z (by fun_prop),h.pos,?_⟩
  intro r e l i j
  rw [entry,iteratedFDeriv_comp_add_left]
  exact h.estimate r e l i j

variable {S : ℝ} (ct : ChartBounds G ε C₀ D₀ R S f)
  (l : ∀ i ≤ 3, ∀ x ∈ closedBall 0 R, Spatial G ε 8 B₀ x (U i))
include ct l

theorem ChartBounds.source_spatial (q : ‖point R f‖ ≤ R/2) (hj : j ≤ 3)
    {x : Space I} (hx : x ∈ ball 0 (R/2)) :
    Spatial G ε 8 (B₀+D₀) x (source R f U j) := by
  have e := (l j hj _ (in_cube q (ball_subset_closedBall hx))).shift
  rw [source]
  split
  · exact e.add (ct.determinant _ hx)
  exact e.weaken le_rfl le_rfl (le_add_of_nonneg_right ct.logSize)

end Coordinates

end KSVacuum.Hessian

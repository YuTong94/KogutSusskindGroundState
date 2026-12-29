import KSVacuum.LocalJetIntegration

/-!
# Passing spatial tests through compact parameter integrals
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {U : Set (I → ℝ)} (o : IsOpen U) (a : x ∈ U) {L : (I → ℝ) → ℝ → ℝ}

theorem integral_absolute {f : ℝ → ℝ} (e : ∀ t ∈ Set.Icc (0:ℝ) 1, |f t| ≤ B) :
    |∫ t in (0:ℝ)..1, f t| ≤ B := by
  have v (t : ℝ) (h : t ∈ Set.uIoc (0:ℝ) 1) : ‖f t‖ ≤ B := by
    rw [Real.norm_eq_abs]
    rw [Set.uIoc_of_le zero_le_one] at h
    exact e _ (Set.Ioc_subset_Icc_self h)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const v

include o a

theorem Test.integrate (h : Joint U L)
    (v : ∀ t ∈ Set.Icc (0:ℝ) 1, Test x n w B (fun y => L y t)) :
    Test x n w B (fun y => ∫ t in (0:ℝ)..1, L y t) := by
  refine ⟨h.smooth o a,(v 0 (Set.left_mem_Icc.mpr zero_le_one)).pos,?_,?_⟩
  · intro r e j
    rw [h.entries o a]
    exact integral_absolute fun t ht => (v t ht).bound r e j
  intro r e j k
  rw [h.entries o a]
  exact integral_absolute fun t ht => (v t ht).leg r e j k

theorem MatrixTest.integrate {F : (I → ℝ) → ℝ → Mat I}
    (h : ∀ i j, Joint U (fun z t => F z t i j))
    (v : ∀ t ∈ Set.Icc (0:ℝ) 1, MatrixTest G α n B x (fun y => F y t)) :
    MatrixTest G α n B x (fun y => Hessian.integral (F y)) := by
  intro i j
  exact Test.integrate o a (h i j) fun t ht => v t ht i j

end KSVacuum.Hessian.Coordinates

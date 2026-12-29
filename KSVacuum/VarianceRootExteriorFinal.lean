import KSVacuum.VarianceRootExteriorAdvance

/-!
# Exterior stability of each rooted diagonal coefficient up to total order three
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
variable (r : 0 < R) (b : 0 ≤ B) (c : 0 ≤ C)
  (u : ∀ x, Test x 4 (attenuate G β i) B f)
  (w : ∀ x, Test x 4 (attenuate G β i) B g)
  (m : ∀ y ∈ closedBall 0 R, |f y - g y| ≤ C * depthWeight G α a S i)
variable {J : Type} [Fintype J] {ρ : J → I} (o : Occupancy ρ D) (hD : 0 ≤ D)
  {Y Z : J → (I → ℝ) → ℝ}
variable {p₀ : (I → ℝ) → I → ℝ} {U U' : Fields I} {W W' : J → Fields I} {s t k₀ r₀ r₁ : ℕ}


def contractedRate (α : ℝ) := α/2/2/2/2/2/2/2/2/2

def contractedCost (V β B C D R : ℝ) (d : ℕ) :=
  let C₁ := stepChange V β B C D R d
  let C₂ := stepChange V β B C₁ D (R/2/2) d
  4*stepChange V β B C₂ D (R/2/2/2/2) d

attribute [local irreducible] stepChange

include p in
theorem contracted_pos : 0 < contractedRate α := by
  unfold contractedRate
  positivity

include c in
theorem contracted_nonneg (V β B D R : ℝ) (d : ℕ) : 0 ≤ contractedCost V β B C D R d :=
  mul_nonneg (by norm_num) (step_nonneg (step_nonneg (step_nonneg c ..) ..) ..)

namespace ComparedRoots

variable (z₀ : ComparedRoots G V β B D d p₀ ρ U W U' W')
  (start : ∀ j, ∀ r ≤ 3, ∀ x ∈ closedBall 0 R,
    |W j r x - W' j r x| ≤ C * depthWeight G α a S (ρ j))

omit [Fintype J] in
include start in
theorem initial : LayerChange G α a S R C 0 ρ U W U' W' := by
  intro s hs r h j x hx
  rw [Nat.eq_zero_of_le_zero hs,seed,seed]
  exact start j r (by omega) x hx

include p l r c z₀ start in
theorem final_part (j : J) (e : n ≤ 3) :
    |part U (W j) n 0 - part U' (W' j) n 0| ≤
      contractedCost V β B C D R d * depthWeight G (contractedRate α) a S (ρ j) := by
  have f₁ := z₀.advance p l r c (initial start) (by norm_num)
  have c₁ := step_nonneg c V β B D R d
  have f₂ := z₀.advance (by positivity) (by linarith) (by positivity) c₁ f₁ (by norm_num)
  have c₂ := step_nonneg c₁ V β B D (R/2/2) d
  have f₃ := z₀.advance (by positivity) (by linarith) (by positivity) c₂ f₂ (by norm_num)
  have c₃ := step_nonneg c₂ V β B D (R/2/2/2/2) d
  have hx : (0 : I → ℝ) ∈ closedBall 0 (R/2/2/2/2/2/2) := mem_closedBall_self (by positivity)
  unfold part
  refine sum_four_difference e c₃ depth_pos.le ?_
  intro s hs
  rw [mem_range] at hs
  exact f₃ s (by omega) (n-s) (by omega) j 0 hx

end ComparedRoots

end KSVacuum.Perturbed.Variance.Roots

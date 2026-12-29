import KSVacuum.VarianceRootSplit

/-!
# Taking a distinguished free derivative through the heat operators
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {J : Type} [Fintype J] {x : J → ℝ} {f g : (J → ℝ) → ℝ}
    {p : (J → ℝ) → J → ℝ} {U : Fields J} {i j : J} {r s n : ℕ}

theorem grad_second (a : Regular p f) (i j : J) (x : J → ℝ) :
    grad i (grad j f) x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
  have d := (a.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x)
  let L := ContinuousLinearMap.apply ℝ ℝ (axis j)
  change fderiv ℝ (L ∘ fderiv ℝ f) x (axis i) = _
  rw [(L.hasFDerivAt.comp x (d.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem grad_commute (a : Regular p f) (i j : J) :
    grad i (grad j f) = grad j (grad i f) := by
  funext y
  rw [grad_second a,grad_second a]
  exact a.smooth.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem grad_laplacian (a : Regular p f) (i : J) : grad i (lap f) = lap (grad i f) := by
  unfold lap
  rw [grad_sum (F := fun j => grad j (grad j f)) (fun j _ => (a.derivative j).derivative j)]
  funext y
  refine sum_congr rfl fun j _ => ?_
  rw [grad_commute (a.derivative j) i j,grad_commute a i j]

theorem grad_pair (a : Regular p f) (b : Regular p g) (i : J) :
    grad i (join f g) = fun y => join (grad i f) g y + join (grad i g) f y := by
  unfold join
  rw [grad_sum (F := fun j y => grad j f y * grad j g y)
    (fun j _ => (a.derivative j).mul (b.derivative j))]
  funext y
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [grad_commute a j i,grad_commute b j i]
  have t := ((a.derivative j).diff y).hasFDerivAt.mul ((b.derivative j).diff y).hasFDerivAt
  change grad i (grad j f * grad j g) y = _
  rw [grad,t.fderiv]
  change grad j f y * grad i (grad j g) y + grad j g y * grad i (grad j f) y = _
  ring

theorem grad_difference (a : Regular p f) (b : Regular p g) (i : J) :
    grad i (fun y => f y - g y) = fun y => grad i f y - grad i g y := by
  funext y
  have d := (a.diff y).hasFDerivAt.sub (b.diff y).hasFDerivAt
  change grad i (f-g) y = _
  rw [grad,d.fderiv]
  rfl

end KSVacuum.Perturbed.Variance.Roots

import KSVacuum.VarianceClass
import KSVacuum.IntegratedShift

/-!
# Closed differential operations in the Gaussian variance recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}
open Hessian.Coordinates

def grad (i : I) (f : (I → ℝ) → ℝ) (x : I → ℝ) :=
  fderiv ℝ f x (axis i)

def lap (f : (I → ℝ) → ℝ) (x : I → ℝ) := ∑ i, grad i (grad i f) x

def join (f g : (I → ℝ) → ℝ) (x : I → ℝ) := ∑ i, grad i f x * grad i g x

theorem Regular.derivative (a : Regular p f) (i : I) : Regular p (grad i f) := by
  refine ⟨(a.smooth.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := axis i)),fun x => ?_⟩
  filter_upwards [(a.local_eq x).fderiv (𝕜 := ℝ)] with z hz
  rw [fderiv_comp_add_left,fderiv_comp_add_left] at hz
  simp only [grad,hz]

theorem Regular.laplacian (a : Regular p f) : Regular p (lap f) :=
  Regular.sum (A := fun i => grad i (grad i f)) fun i _ => (a.derivative i).derivative i

theorem Regular.pair (a : Regular p f) (b : Regular p g) : Regular p (join f g) :=
  Regular.sum (A := fun i x => grad i f x * grad i g x) fun i _ =>
    (a.derivative i).mul (b.derivative i)

theorem Regular.diff (a : Regular p f) (x : I → ℝ) : DifferentiableAt ℝ f x :=
  a.smooth.contDiffAt.differentiableAt (by simp)

theorem Regular.direction [DecidableEq I] (a : Regular p f) (i : I) :
    Direction i f (grad i f) := by
  intro x t
  have u : (fun s => x + Pi.single i s) = fun s : ℝ => x + s • axis i := by
    ext s j
    simp [Pi.single_apply,axis_at]
  have d : HasDerivAt (fun s => x + Pi.single i s) (axis i) t := by
    rw [u]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (axis i)).const_add x
  exact (a.diff _).hasFDerivAt.comp_hasDerivAt t d

end KSVacuum.Perturbed.Variance

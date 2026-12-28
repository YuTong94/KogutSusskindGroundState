import KSVacuum.GaussianConstant
import KSVacuum.PinRows
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fréchet gradient of the transverse Gaussian insertion
-/

noncomputable section
open InnerProductSpace MeasureTheory
namespace KSVacuum.Oscillator
open Hodge

theorem quad_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (h : T.IsSymmetric) (x : E) :
    HasGradientAt (fun y => (1/2:ℝ) * inner ℝ y (T y)) (T x) x := by
  have he := ((hasFDerivAt_id x).inner ℝ T.toContinuousLinearMap.hasFDerivAt).const_mul (1/2:ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert he using 1
  · rfl
  ext y
  change inner ℝ (T x) y = (1/2:ℝ) * (inner ℝ x (T y) + inner ℝ y (T x))
  rw [← h x y,real_inner_comm (T x) y]
  ring

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

def potential (u : Space N) := pinMass r (field hn u)/2

theorem gradient_eq (u : Space N) :
    gradient (potential hn r) u = pinOperator hn r u := by
  have hp : (pinOperator hn r).IsSymmetric :=
    (LinearMap.isSymmetric_adjoint_comp_self _).add (LinearMap.isSymmetric_adjoint_comp_self _)
  have e : potential hn r = (fun v => (1/2:ℝ) * inner ℝ v (pinOperator hn r v)) := by
    funext v
    rw [pinOperator_energy,potential]
    ring
  rw [e]
  exact (quad_gradient hp u).gradient

theorem gradient_bound (m : ℕ) (hm : 1 < m) (u : Space N) :
    let p := potential hn (Plan.manuscript m hm N).2
    ‖gradient p u‖^2 ≤ 64*(m:ℝ)*p u := by
  dsimp only
  rw [gradient_eq]
  exact pin_gradient m hm hn u

theorem gradient_mean (m : ℕ) (hm : 1 < m) [MeasurableSpace (Space N)] [BorelSpace (Space N)]
    {ν : Measure (Space N)}
    (hi : Integrable (potential hn (Plan.manuscript m hm N).2) ν) :
    let p := potential hn (Plan.manuscript m hm N).2
    (∫ u, ‖gradient p u‖^2 ∂ν) ≤ 64*(m:ℝ) * ∫ u, p u ∂ν := by
  let p := potential hn (Plan.manuscript m hm N).2
  have he : Continuous (gradient p) := by
    have e : gradient p = pinOperator hn (Plan.manuscript m hm N).2 :=
      funext (gradient_eq hn _)
    rw [e]
    exact LinearMap.continuous_of_finiteDimensional _
  have h := hi.const_mul (64*(m:ℝ))
  have hg : Integrable (fun u => ‖gradient p u‖^2) ν := by
    apply h.mono' (he.norm.pow 2).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
    exact gradient_bound hn m hm u
  dsimp only
  rw [← integral_const_mul]
  exact integral_mono hg h (gradient_bound hn m hm)

end KSVacuum.Oscillator

import KSVacuum.VarianceIntegral

/-!
# Computing the integrated dilation derivative as a Laplacian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def dilation (f : (I → ℝ) → ℝ) (s : ℝ) (x : I → ℝ) :=
  ∑ i, x i * grad i f (s • x)

theorem dilation_eq (f : (I → ℝ) → ℝ) (s : ℝ) (x : I → ℝ) :
    dilation f s x = fderiv ℝ f (s • x) x := by
  rw [← Hessian.Coordinates.linear_sum]
  unfold dilation grad
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem Regular.dilation_valid (h : Regular p f) (v : CompactRange p) (hz : 0 < z)
    (hu : z ≤ 1) (s : ℝ) : Valid z (dilation f s) :=
  Valid.sum (A := fun i x => x i * grad i f (s • x))
    fun i => (h.derivative i).mixed v hz hu s i

theorem Regular.trace (h : Regular p f) (v : CompactRange p) (hz : 0 < z)
    (hu : z ≤ 1) (s : ℝ) :
    integral z (dilation f s) = z*(s*integral z (fun x => lap f (s • x))) := by
  unfold dilation lap
  rw [integral_sum (A := fun i x => x i * grad i f (s • x))
    (fun i => (h.derivative i).mixed v hz hu s i)]
  rw [integral_sum (A := fun i x => grad i (grad i f) (s • x))
    (fun i => ((h.derivative i).derivative i).sample v hz s),mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => (h.derivative i).gaussian v hz hu s i

theorem Regular.exp_neg (h : Regular p f) : Regular p (fun x => exp (-(f x))) := by
  refine ⟨h.smooth.neg.exp,fun x => ?_⟩
  filter_upwards [h.local_eq x] with u hu
  simp only [hu]

theorem grad_exp (h : Regular p f) (i : I) :
    grad i (fun x => exp (-f x)) = fun x => exp (-f x)*(-grad i f x) := by
  funext x
  have a := (h.exp_neg.direction i x 0).unique ((h.direction i x 0).neg.exp)
  simpa only [Pi.neg_apply,Pi.single_zero,add_zero] using a

theorem lap_exp (h : Regular p f) (x : I → ℝ) :
    lap (fun x => exp (-f x)) x = (join f f x - lap f x)*exp (-f x) := by
  rw [join,lap,lap,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  have a := ((h.exp_neg.derivative i).direction i x 0)
  rw [grad_exp h i] at a
  have b := (h.exp_neg.direction i x 0).mul (((h.derivative i).direction i x 0).neg)
  have e := a.unique b
  rw [grad_exp h i] at e
  simp only [Pi.neg_apply,Pi.single_zero,add_zero] at e
  rw [grad_exp h i,e]
  ring

end KSVacuum.Perturbed.Variance

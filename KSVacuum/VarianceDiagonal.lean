import KSVacuum.VarianceLinear

/-!
# Collecting total degree after the change from variance time to unit time
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def layer (U : Fields I) (n : ℕ) : Fields I :=
  fun s => if s ≤ n then coeff U s (n-s) else fun _ => 0

def order (U : Fields I) (t : ℝ) : Fields I := fun n => cubic t (layer U n)

def velocity (U : Fields I) (t : ℝ) : Fields I := fun n => speed t (layer U n)

def flow (U : Fields I) (z t : ℝ) := cubic z (order U t)

def rate (U : Fields I) (z t : ℝ) := cubic z (velocity U t)

theorem Data.layers (h : Data p U) (n : ℕ) : Data p (layer U n) := by
  intro s
  unfold layer
  split
  · exact h.regular _ _
  exact Regular.const _

theorem Data.orders (h : Data p U) (t : ℝ) : Data p (order U t) :=
  fun n => (h.layers n).cubic_reg t

theorem Data.flow_reg (h : Data p U) (z t : ℝ) : Regular p (flow U z t) :=
  (h.orders t).cubic_reg z

theorem Data.velocity_reg (h : Data p U) (t : ℝ) : Data p (velocity U t) :=
  fun n => (((h.layers n) 1).add (((h.layers n) 2).scale (2*t))).add
    (((h.layers n) 3).scale (3*t^2))

theorem Data.rate_reg (h : Data p U) (z t : ℝ) : Regular p (rate U z t) :=
  (h.velocity_reg t).cubic_reg z

theorem flow_zero (U : Fields I) (z : ℝ) : flow U z 0 = cubic z U := by
  have e : order U 0 = U := by
    funext n x
    simp [order,cubic,layer,initial]
  rw [flow,e]

theorem flow_rate (U : Fields I) (z t : ℝ) (x : I → ℝ) :
    HasDerivAt (fun s => flow U z s x) (rate U z t x) t := by
  have a (n) := cubic_deriv (layer U n) x t
  exact (((a 0).add ((a 1).const_mul z)).add ((a 2).const_mul (z^2))).add
    ((a 3).const_mul (z^3))

omit [Fintype I] in
theorem grad_zero (i : I) : grad i (fun _ => 0) = (fun _ => 0) := by
  ext x
  simp [grad]

theorem lap_zero : lap (I := I) (fun _ => 0) = (fun _ => 0) := by
  ext x
  simp [lap,grad_zero]

theorem join_zero (f : (I → ℝ) → ℝ) : join f (fun _ => 0) = (fun _ => 0) := by
  ext x
  simp [join,grad_zero]

theorem zero_join (f : (I → ℝ) → ℝ) : join (fun _ => 0) f = (fun _ => 0) := by
  ext x
  simp [join,grad_zero]

end KSVacuum.Perturbed.Variance

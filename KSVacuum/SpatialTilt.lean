import KSVacuum.FirstFailure
import KSVacuum.Tilt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tilted gradient control from unpinned spatial marginals

The base measure is the unnormalized ring measure of mass exp U.
The event bound is required only at the chosen insertion. This file
makes the dependence on the spatial failure probabilities explicit.
-/

noncomputable section
open MeasureTheory Real
namespace KSVacuum
variable {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {A : Ω → Links} {δ : ℕ → ℝ}

def Plan.event (r : Plan N M) (A : Ω → Links) (δ : ℕ → ℝ) (k : ℕ) :=
  {ω | r.failure (A ω) δ k}

theorem Plan.penalty_integral (r : Plan N M)
    (hm : ∀ k ∈ r.inputs, MeasurableSet (r.event A δ k)) :
    Integrable (fun ω => r.penalty (A ω) δ) μ ∧
    (∫ ω, r.penalty (A ω) δ ∂μ) =
      ∑ k ∈ r.inputs, μ.real (r.event A δ k) * (k:ℝ)^4 := by
  classical
  let f (k : ℕ) : Ω → ℝ := (r.event A δ k).indicator (fun _ => (k:ℝ)^4)
  have hi (k) (h : k ∈ r.inputs) : Integrable (f k) μ :=
    (integrable_const _).indicator (hm k h)
  have e : (fun ω => r.penalty (A ω) δ) = fun ω => ∑ k ∈ r.inputs, f k ω := by
    funext ω
    simp only [penalty, f, Set.indicator, event, Set.mem_ofPred_eq]
  rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro k hk
  exact integral_indicator_const _ (hm k hk)

theorem Plan.penalty_cost (r : Plan N M) {U : ℝ} {p : ℕ → ℝ}
    (hm : ∀ k ∈ r.inputs, MeasurableSet (r.event A δ k))
    (hb : ∀ k ∈ r.inputs, μ.real (r.event A δ k) ≤ exp U * p k) :
    (∫ ω, r.penalty (A ω) δ ∂μ) ≤ exp U * ∑ k ∈ r.inputs, p k * (k:ℝ)^4 := by
  rw [(r.penalty_integral (μ := μ) hm).2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb k hk) (by positivity)

def pinRate (m : ℕ) (hm : 1 < m) (N : ℕ) (δ : ℕ → ℝ) :=
  128 * exp (growth (m^2) * ∑ j ∈ Finset.range (Plan.manuscript m hm N).2.depth, δ j)

theorem spatial_tilt (m : ℕ) (hm : 1 < m) (hm' : 36 ≤ m) (hn : 0 < N)
    {x : ℝ} (hx : 0 < x) (ha : ∀ ω, Unitary (A ω)) (hp : ∀ ω, Periodic N (A ω))
    (hδ : ∀ j, 0 ≤ δ j) {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1)
    {p : ℕ → ℝ} (hpos : ∀ k, 0 ≤ p k) {L₀ L B U M P : ℝ}
    (hbase : U - B ≤ L₀) (hdrop : L₀ - L ≤ 1) :
    let r := (Plan.manuscript m hm N).2
    let C := pinRate m hm N δ
    let F := physicalPin m hm N x
    let g := fun ω => x * (linkDirections hn (A ω)).gradientSq F
    (∀ k ∈ r.inputs, MeasurableSet (r.event A δ k)) →
    (∀ k ∈ r.inputs, μ.real (r.event A δ k) ≤ exp U * p k) →
    Integrable (fun ω => w ω * g ω) μ →
    Integrable (fun ω => w ω * F (A ω)) μ →
    (∫ ω, w ω * g ω ∂μ) = exp L * M →
    (∫ ω, w ω * F (A ω) ∂μ) = exp L * P →
    M ≤ C * m * P + exp (1+B) * (C/x * ∑ k ∈ r.inputs, p k * (k:ℝ)^4) := by
  intro r C F g he hprob hi hj hg hf
  have hc : 0 ≤ C := by unfold C pinRate; positivity
  have hcost := r.penalty_cost he hprob
  have hsum : 0 ≤ ∑ k ∈ r.inputs, p k * (k:ℝ)^4 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hpos _) (by positivity))
  apply Tilt.physical_gradient (p := fun ω => F (A ω)) (g := g)
    (f := fun ω => C/x * r.penalty (A ω) δ) hw
    (fun ω => mul_nonneg (by positivity) (r.penalty_nonneg _ _))
    (fun ω => physicalPin_failure_bound m hm hm' hn hx (ha ω) (hp ω) hδ)
    hi hj ((r.penalty_integral he).1.const_mul _) hg hf hbase (by positivity) _ hdrop
  rw [integral_const_mul, mul_left_comm (exp U)]
  exact mul_le_mul_of_nonneg_left hcost (by positivity)

end KSVacuum

import KSVacuum.MatchingTriple

/-!
# One descending transition, from local estimates to the stage comparison
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

open scoped Potential
variable {U B : Type} [MeasurableSpace U] [MeasurableSpace B]
    {Y : Stage U B} {τ σ σ' : Measure U} {l : ℝ}

open ProbabilityTheory Scales
open scoped ProbabilityTheory
variable {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z] {X : Stage T Z}

structure ChartStep (X : Stage T Z) (Y : Stage U B) (l : ℝ) where
  target : Kernel T U
  source : Kernel T U
  [sf : IsSFiniteKernel source]
  next : Y.target = target ∘ₘ X.target
  next' : Y.source = source ∘ₘ X.source
  charts : ∀ x ∈ X.strict, ∀ y ∈ X.strict, ∀ z ∈ X.regular, X.band z = X.pair (x,y) →
    Nonempty (Triple Y (target z) (source x) (source y) l)

def ChartStep.descent (s : ChartStep X Y l) : X.Descent Y (discount l) := by
  let := s.sf
  refine ⟨s.target,s.source,s.next,s.next',?_⟩
  intro x hx y hy z hz h
  obtain ⟨a⟩ := s.charts x hx y hy z hz h
  exact a.comparison

def collar (γ A r : ℝ) := r⁻¹ * exp (-γ * (A*log (1/r)))

theorem chart_loss {r A γ v c C C₁ C₂ : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hg : 5 ≤ γ*A)
    (hs : D ≤ C₁ * collar γ A r) (ht : E ≤ C₂ * collar γ A r)
    (hn : 0 ≤ C₁+C₂) (h : C₁+C₂ ≤ C*v)
    (hu : L ≤ C*v * tail c r) :
    D+E+L ≤ C*v*(r^4 + tail c r) := by
  rw [mul_add]
  refine add_le_add (le_trans (add_le_add hs ht) ?_) hu
  rw [← add_mul]
  exact mul_le_mul h (Cube.collar_cost hr hr' hg)
    (by unfold collar; positivity) (hn.trans h)

end KSVacuum.Bands

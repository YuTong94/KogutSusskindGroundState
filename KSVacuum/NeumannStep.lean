import KSVacuum.NeumannChart

/-!
# Descending from a matching parent triple with analytic chart data
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann


open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable {F Y U V : Type} [MeasurableSpace F] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] {l : ℝ}
    {X : Stage F Y} {Z : Stage U V}

structure Step (X : Stage F Y) (Z : Stage U V) (l : ℝ) where
  target : Kernel F U
  source : Kernel F U
  [sf : IsSFiniteKernel source]
  next : Z.target = target ∘ₘ X.target
  next' : Z.source = source ∘ₘ X.source
  charts : ∀ x ∈ X.strict, ∀ y ∈ X.strict, ∀ z ∈ X.regular, X.band z = X.pair (x,y) →
    Nonempty (Chart Z (target z) (source x) (source y) l)

def Step.descent (s : Step X Z l) : X.Descent Z (discount l) := by
  let := s.sf
  refine ⟨s.target,s.source,s.next,s.next',?_⟩
  intro x hx y hy z hz h
  obtain ⟨a⟩ := s.charts x hx y hy z hz h
  exact a.comparison

/-- The compact-range reduction can use either form of local data. -/
inductive Evidence (X : Stage F Y) (Z : Stage U V) (l : ℝ)
  | analytic (step : Step X Z l)
  | scores (step : ChartStep X Z l)

def Evidence.descent : Evidence X Z l → X.Descent Z (discount l)
  | .analytic s => s.descent
  | .scores s => s.descent

instance : Coe (ChartStep X Z l) (Evidence X Z l) := ⟨Evidence.scores⟩
instance : Coe (Step X Z l) (Evidence X Z l) := ⟨Evidence.analytic⟩

end KSVacuum.Neumann

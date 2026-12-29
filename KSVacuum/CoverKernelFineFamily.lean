import KSVacuum.CoverKernelFinePair

/-!
# Separating the regular-history outputs from the Gaussian comparisons
-/

noncomputable section
open Finset Real
open scoped Classical Quaternion
namespace KSVacuum.Physical.Microscopic

open Haar Weak Oscillator TimeRing

variable {m N : ℕ} {hm : 1 < m} {q : Threshold} {c x J : ℝ}
  {d : Size N} {p : Constants m q c} {g : Split m hm N x}
  {hx : 0 < x} {hδ : 0 < c*g.b/x}

/-- The two physical histories for each large count in the weak range. -/
def PairsAt (hm : 1 < m) (p : Constants m q c) (J x : ℝ) : Prop :=
  ∀ (hx : 0 < x) {N : ℕ} (d : Size N), (m:ℝ)^2*R x^2 ≤ N →
    ∃ (g : Split m hm N x) (hδ : 0 < c*g.b/x), Nonempty (RegularPair d p g hx hδ J)

structure PairedInput (hm : 1 < m) (p : Constants m q c) (J : ℝ) : Prop where
  positive : 0 < c
  count : 3*p.chart.C ≤ p.D
  large : 2 ≤ p.K
  nonnegative : 0 ≤ J
  estimates : Weak.small (PairsAt hm p J)

namespace PairsAt
variable (a : PairsAt hm p J x)

def experiment (hx : 0 < x) (d : Size N) (e : (m:ℝ)^2*R x^2 ≤ N) :=
  (a hx d e).choose

theorem positive (hx : 0 < x) (d : Size N) (e : (m:ℝ)^2*R x^2 ≤ N) :
    0 < c*(a.experiment hx d e).b/x :=
  (a hx d e).choose_spec.choose

def pair (hx : 0 < x) (d : Size N) (e : (m:ℝ)^2*R x^2 ≤ N) :
    RegularPair d p (a.experiment hx d e) hx (a.positive hx d e) J :=
  Classical.choice (a hx d e).choose_spec.choose_spec

def TerminalCharts : Prop :=
  ∀ (hx : 0 < x) {N : ℕ} (d : Size N) (e : (m:ℝ)^2*R x^2 ≤ N),
    Nonempty (a.pair hx d e).Charts

end PairsAt

/-- The shifted Gaussian normalizations are extra information about the
retained actions. This construction uses the already selected pair. -/
def PairedInput.complete (s : PairedInput hm p J)
    (charts : Weak.small fun x => ∀ a : PairsAt hm p J x, a.TerminalCharts) :
    WeakInput hm where
  q := q
  c := c
  positive := s.positive
  p := p
  count := s.count
  large := s.large
  J := J
  nonnegative := s.nonnegative
  estimates := by
    apply (s.estimates.and charts).mono
    rintro x _ _ ⟨a,h⟩ hx N d e
    obtain ⟨w⟩ := h a hx d e
    exact ⟨a.experiment hx d e,a.positive hx d e,⟨(a.pair hx d e).comparison w⟩⟩

end KSVacuum.Physical.Microscopic

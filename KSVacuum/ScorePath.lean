import KSVacuum.GibbsPins

/-!
# A pair of restrictions along a segment of pin values

The log weights can be extended a little past the segment. Only
the derivatives on the segment enter the loss.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

open ProbabilityTheory
open scoped Topology

structure ScorePath (Ω : Type) [MeasurableSpace Ω] where
  F : ℝ → Ω → ℝ
  G : ℝ → Ω → ℝ
  s : Set ℝ
  near : ∀ t ∈ Icc (0:ℝ) 1, s ∈ 𝓝 t
  M : ℝ
  b : ℝ
  meas : ∀ t ∈ s, Measurable (F t)
  grad : ∀ t ∈ s, Measurable (G t)
  bound : ∀ t ∈ s, ∀ z, |F t z| ≤ M ∧ |G t z| ≤ b
  deriv : ∀ t ∈ s, ∀ z, HasDerivAt (fun u => F u z) (G t z) t

namespace ScorePath
variable (p q : ScorePath Ω)

def partition (ρ : Measure Ω) (t : ℝ) := Cube.logIntegral ρ (p.F t)
def mean (ρ : Measure Ω) (t : ℝ) := ∫ z, p.G t z ∂ρ.tilted (p.F t)

theorem mem {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : t ∈ p.s :=
  mem_of_mem_nhds (p.near t h)

variable [IsFiniteMeasure ρ] [NeZero ρ]

theorem diff {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (p.partition ρ) (p.mean ρ t) t :=
  Cube.score (p.near t h) p.meas (p.grad t (p.mem h))
    (M := p.M) (B := p.b) (fun a ha z =>
      ⟨(abs_le.mp (p.bound a ha z).1).2,(p.bound a ha z).2⟩) p.deriv

omit [NeZero ρ] in
theorem int {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun z => exp (p.F t z)) ρ :=
  (Potential.mk (p.F t) (p.meas _ (p.mem h)) p.M
    (fun z => (abs_le.mp (p.bound t (p.mem h) z).1).2)).int _

def cov (ρ : Measure Ω) (t u : ℝ) := covariance (p.G t) (p.F t - q.F t)
  (ρ.tilted (p.F t + fun z => u*(p.F t - q.F t) z))

theorem compare {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hd : ∀ z, |q.G t z - p.G t z| ≤ D)
    (he : ∀ u ∈ Icc (-1:ℝ) 0, |p.cov q ρ t u| ≤ E) :
    |q.mean ρ t - p.mean ρ t| ≤ E + D := by
  have a := p.mem ht
  have b := q.mem ht
  refine Cube.score_difference (p.int ht) (q.int ht) ((p.meas t a).sub (q.meas t b))
    (p.grad t a) (q.grad t b) (A := p.M + q.M) (B := p.b) ?_
    (fun z => (p.bound _ a z).2) hd he
  exact fun z => (abs_sub _ _).trans (add_le_add (p.bound _ a z).1 (q.bound _ b z).1)

end ScorePath
end KSVacuum.Bands

import KSVacuum.CoverKernelCompactLocalProof
import KSVacuum.CoverKernelCompactUniform

/-!
# The full compact reduction to a theorem for one fixed rectangular window
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Physical FixedStop
namespace MicroSlice.Parameters

variable {m N J : ℕ} {c x₀ X x ρ D d : ℝ} {p : Parameters m c}
  {s : p.Cutoffs x₀ X J ρ} (hm : 1 < m)

theorem uniform_bands (p : Parameters m c)
    (h : ∀ w ∈ standardWindows m p.positive, WindowBands w.2 p.α p.A (scale c) p.β) :
    p.UniformBands := by
  intro x₀ hx X
  apply (finite_bands h).mono
  intro ρ _ _ e r
  obtain ⟨L,D,d,l,u,v,b⟩ := e r
  refine ⟨200,D,d,le_rfl,u,v,?_⟩
  apply (band_control (floor_pos hx p.time) (m^2) c b).mono
  intro z _ _ q s₀ eq _ N _ x a _ G S g
  subst z
  exact a.local_proof g r l u v q

/-- The single-window input may depend on the analytic constants of that window,
but makes no reference to a common periodic volume or number of transfers. -/
def LocalEstimates (p : Parameters m c) : Prop :=
  ∀ {k : ℕ} (w : Window k), RatioOK k (ratePrice (scale c) p.β) →
    WindowBands w p.α p.A (scale c) p.β

namespace LocalEstimates
variable (h : p.LocalEstimates)
include h

theorem uniform : p.UniformBands := p.uniform_bands fun w hw => h _ (p.ratios w hw)

theorem compact (hx : 0 < x₀) (X : ℝ) : Nonempty (BareCompact hm x₀ X) :=
  h.uniform.compact hm hx X

theorem gap_normalized (hx : 0 < x₀) (X : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ} (n : Size N) {x u : ℝ}, x ∈ Set.Icc x₀ X →
      u ∈ Set.Icc (0:ℝ) 1 → γ ≤ gap n.pos hm x u / x :=
  h.uniform.gap_normalized hm hx X

end LocalEstimates

end MicroSlice.Parameters

end KSVacuum.Haar.Forest.Rect.Mesh

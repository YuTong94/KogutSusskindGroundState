import KSVacuum.RegularUpperMoment
import KSVacuum.RegularUpperNormalize

/-!
# Restricted exponential moments under the true normalized microscopic density
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {L H R θ D γ J K : ℝ}

open RegularAction
namespace GridRun
variable {t : GridRun X Y c B β n} {i : ℕ} {R : ℝ}
  {scale scalar price : ℕ → ℝ} {G : ℕ → Entries}
  (s : t.HistorySteps α A ρ scale G scalar price)
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ)

include s m

theorem HistorySteps.pass_total (hi : i ≤ n) :
    (∫⁻ x in t.passes scale ρ i hi, φ x ∂(t.level 0).haar) =
      ∫⁻ y, t.historyDensity scale ρ φ i hi y ∂(t.level i).haar := by
  simpa only [one_mul] using
    s.history_test m hi (ψ := fun _ => 1) measurable_const (fun _ => ENNReal.one_ne_top)

theorem HistorySteps.bound_test (hi : i ≤ n) {ψ : (t.level i).Links → ℝ≥0∞}
    (a : Measurable ψ) (p : ∀ y, ψ y ≠ ⊤) {M : ℝ≥0∞}
    (v : (∫⁻ y, ψ y * t.historyDensity scale ρ φ i hi y ∂(t.level i).haar) ≤
      M * ∫⁻ y, t.historyDensity scale ρ φ i hi y ∂(t.level i).haar) :
    (∫⁻ x in t.passes scale ρ i hi, ψ (t.historyField i hi x) ∂(t.level 0).law φ) ≤ M := by
  have u : Measurable (fun x => ψ (t.historyField i hi x)) := a.comp (t.historyField_measurable hi)
  refine GridLevel.law_bound m u (t.passes_measurable _ _ hi) ?_
  rw [s.history_test m hi a p,s.pass_total m hi]
  exact v

variable (hi : i ≤ n)
  (h : (t.level i).Tracked ρ (scale i) (G i) S E (t.historyDensity scale ρ φ i hi))
  (p : 0 < α) (b : 0 < scale i) (u : scale i ≤ 1) (g : Series.Admissible (G i) α C)
  (q : 0 < γ) (a : Assignment (t.level i).D γ J K) (v : MomentReady ρ (scale i))

include h p b u g q a v

theorem HistorySteps.partition_pos : 0 < (t.level 0).partition φ := by
  refine lt_of_lt_of_le ?_ (setLIntegral_le_lintegral (μ := (t.level 0).haar)
    (t.passes scale ρ i hi) φ)
  rw [s.pass_total m hi]
  exact h.mass_pos p b u g q a v

theorem HistorySteps.restricted_moment (d : E ≤ L * (t.level i).sites)
    (lo : ∀ x ∈ (t.level i).good ρ (scale i),
      θ * wilson x / scale i - H * (t.level i).sites ≤ (t.level i).energy (G i) (scale i) x) :
    (∫⁻ x in t.passes scale ρ i hi,
      (t.level i).tilt θ (scale i) (t.historyField i hi x) ∂(t.level 0).law φ) ≤
      historyExp (momentCost α C γ J H L * (t.level i).sites * log (2 / scale i)) :=
  s.bound_test m hi ((t.level i).tilt_measurable θ (scale i))
    ((t.level i).tilt_finite θ (scale i)) (h.moment p b u g q a v lo d)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh

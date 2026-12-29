import KSVacuum.CoverKernelFineHeat
import KSVacuum.CoverKernelFineEndpoint

/-!
# Taking a measurable density representative through the physical recorded history
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))
variable (d : Size N) (hx : 0 < x) (hδ : 0 < c*g.b/x)
  {φ : ((a.plan.run hc sf r₀ small).level 0).Links → ℝ≥0∞}
  (q : MeasurePreserving a.source (Microscopic.measure d g hx hδ l)
    (((a.plan.run hc sf r₀ small).level 0).haar.withDensity φ))

def initialDensity : ((a.plan.run hc sf r₀ small).level 0).Links → ℝ≥0∞ :=
  letI : NeZero (l*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos a.plan.l_pos a.plan.n_pos) (pow_pos a.plan.m_pos j)).ne'⟩
  MicroSlice.density (heat d g hx hδ)

theorem initial_measurable : Measurable (a.initialDensity hc sf r₀ small d hx hδ) := by
  let : NeZero (l*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos a.plan.l_pos a.plan.n_pos) (pow_pos a.plan.m_pos j)).ne'⟩
  exact heat_density_measurable (T := l*n*m^j) d g hx hδ

theorem initial_law :
    MeasurePreserving a.source (Microscopic.measure d g hx hδ l)
      (((a.plan.run hc sf r₀ small).level 0).haar.withDensity (a.initialDensity hc sf r₀ small d hx hδ)) := by
  let : NeZero l := ⟨a.plan.l_pos.ne'⟩
  let : NeZero (l*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos a.plan.l_pos a.plan.n_pos) (pow_pos a.plan.m_pos j)).ne'⟩
  exact heat_law d g hx hδ (subdivision g a.factor l)

theorem initial_version (e : a.initialDensity hc sf r₀ small d hx hδ =ᵐ[((a.plan.run hc sf r₀ small).level 0).haar] φ) :
    MeasurePreserving a.source (Microscopic.measure d g hx hδ l)
      (((a.plan.run hc sf r₀ small).level 0).haar.withDensity φ) :=
  ⟨a.source.measurable,(a.initial_law hc sf r₀ small d hx hδ).map_eq.trans
    (withDensity_congr_ae e)⟩

def event (ρ : ℝ) : Set (Microscopic.SampleSpace g l) :=
  a.source ⁻¹' (t₀).passes s₀ ρ (j+1) le_rfl

theorem event_measurable (ρ : ℝ) : MeasurableSet (a.event hc sf r₀ small ρ) :=
  a.source.measurable ((t₀).passes_measurable _ _ _)

include q in
theorem event_map (ρ : ℝ) :
    ((Microscopic.measure d g hx hδ l).restrict (a.event hc sf r₀ small ρ)).map a.source =
      (((a.plan.run hc sf r₀ small).level 0).haar.restrict ((t₀).passes s₀ ρ (j+1) le_rfl)).withDensity φ :=
  let m := (t₀).passes_measurable s₀ ρ (i := j+1) le_rfl
  (q.restrict_preimage m).map_eq.trans (restrict_withDensity m φ)

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices

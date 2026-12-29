import KSVacuum.CoverKernelFineEnds
import KSVacuum.FineHistory

/-!
# The terminal endpoint is the final blocked field with its temporal links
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

theorem target_box (U : ((t₀).level (j+1)).Links) :
    a.target hc sf r₀ small U ∈ box (Bond g.L l) x ↔
      U ∈ box (Rect.Edge ((t₀).level (j+1)).N ((t₀).level (j+1)).M
        ((t₀).level (j+1)).T) x := by
  let : NeZero (g.L*m^(j-j)) := ⟨(a.plan.spatial_pos _).ne'⟩
  let : NeZero (l*m^(j-j)) := ⟨(a.plan.temporal_pos _).ne'⟩
  exact report_box (last_count (m := m) (j := j) g.L) (last_count (m := m) (j := j) l)
    x U

def links : Microscopic.SampleSpace g l → Terminal g.L l :=
  a.target hc sf r₀ small ∘ (t₀).historyField (j+1) le_rfl ∘ a.source

theorem links_measurable : Measurable (a.links hc sf r₀ small) :=
  (a.target hc sf r₀ small).measurable.comp
    (((t₀).historyField_measurable le_rfl).comp a.source.measurable)

theorem links_spatial (d : Size N) (z : Microscopic.SampleSpace g l) (b : Fin l) :
    Terminal.spatial g.pos (a.links hc sf r₀ small z) b =
      (Plan.manuscript m hm N).2.atSize (field d.pos (z.1 b)) g.L := by
  refine (a.target_spatial hc sf r₀ small _ b).trans ?_
  refine (final_plane a.shape a.plan hc sf r₀ small (a.source z) b.val).trans ?_
  exact congrArg (fun u => (Plan.manuscript m hm N).2.atSize u g.L)
    (a.source_spatial d.pos z b)

def temporalLinks : Microscopic.SampleSpace g l → Paths (Gauge g.L) l :=
  gauges ∘ a.links hc sf r₀ small

theorem temporal_measurable : Measurable (a.temporalLinks hc sf r₀ small) :=
  gauges_measurable.comp (a.links_measurable hc sf r₀ small)

theorem endpoint (d : Size N) :
    Microscopic.endpoint d g l (a.temporalLinks hc sf r₀ small) = a.links hc sf r₀ small := by
  funext z
  exact last_of_planes d.pos (Plan.manuscript m hm N).2 (z.1) _ g.pos
    (a.links_spatial hc sf r₀ small d z)

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices

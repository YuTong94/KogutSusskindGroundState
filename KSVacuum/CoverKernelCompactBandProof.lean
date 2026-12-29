import KSVacuum.CoverKernelCompactBuild
import KSVacuum.CoverKernelCompactBands
import KSVacuum.CoverKernelCompactSample
import KSVacuum.RegularUpperCompactStage

/-!
# One-step band estimates suffice for the full descending comparison
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Physical Microscopic Projection FixedStop RunPlan
namespace MicroSlice.Parameters.Cutoffs.Sample

variable {m N J : ℕ} {c x₀ X x ρ : ℝ} {p : Parameters m c}
  {s : p.Cutoffs x₀ X J ρ} (a : s.Sample N x) [NeZero N]

variable {G : Entries} {S : ℝ} (g : a.Starts G S) (r : ρ ≤ 1)
local notation "z₀" => spacing m (firstPitch m N) (x/N)
local notation "b₀" => a.descent_steps g s.regular le_rfl
local notation "b₁" => a.descent_steps g s.tight r

def BandProof (D d : ℝ) : Prop :=
  ∃ (W : ℕ → ℕ) (l : ℕ → ℝ),
    W (a.short.j+1) ≤ (a.frameRun.level (a.short.j+1)).T / 8 ∧
    a.frameRun.Comparison b₀ b₁ (a.frameRun.band W false) (a.frameRun.band W true) l ∧
    ∀ i < a.short.j+1, l i ≤ D * (a.frameRun.level (i+1)).sites *
      (z₀ (i+1)^4 + Scales.tail d (z₀ (i+1)))

def stages (W : ℕ → ℕ) :=
  a.frameRun.stages b₀ b₁ (a.frameRun.band W false) (a.frameRun.band W true)

variable {D d : ℝ} (u : 0 ≤ D) (v : 0 < d)
  (tight : ρ ≤ strict CoarseFrame.constant)
  (frame : 400*s.z ≤ ρ * floorLength x₀ c ^ 2)

include tight frame in
theorem template (h : a.BandProof g r D d) :
    ∃ W, Nonempty (Template (T := fun i => (a.frameRun.level i).Links)
      (D := fun i => a.frameRun.BandIndex W i → GroupQ)
      (s.costs u v) (a.stages g r W)) := by
  obtain ⟨W,l,wide,steps,loss⟩ := h
  have f := a.lift.domination s.tight.zone a.lower a.upper le_rfl p.rate p.small
    s.tight.positive tight frame b₀ b₁ wide
  exact ⟨W,⟨a.frameRun.build b₀ b₁ (a.frameRun.band W false) (a.frameRun.band W true)
    l g.pos (a.short.last.le.trans a.short.cut.le) a.retained_cap loss f steps⟩⟩

end MicroSlice.Parameters.Cutoffs.Sample

end KSVacuum.Haar.Forest.Rect.Mesh

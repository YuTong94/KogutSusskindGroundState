import KSVacuum.CoverKernelCompactControl
import KSVacuum.CoverKernelCompactGeometry
import KSVacuum.CoverKernelCompactBandProof

/-!
# Cost bounds at every step of the second physical run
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

local notation "z₀" => spacing m (firstPitch m N) (x/N)
local notation "P₀" => a.lift.plan (by decide : 0 < 2)
local notation "t₀" => frameRun a

variable {G : Entries} {S : ℝ} (g : a.Starts G S)
  {L D d : ℝ} (r : ρ ≤ 1) (l : 0 ≤ L) (u : 0 ≤ D) (v : 0 < d)
  (h : BandControl (standardWindows m p.positive) (m^2) p.α p.A (scale c)
    p.β ρ L D d c (floorLength x₀ c) s.z)

include l u v h in
theorem local_proof : a.BandProof g r D d := by
  have target := a.iterates g s.regular le_rfl
  have source := a.iterates g s.tight r
  have k := a.lengths
  obtain ⟨top,bands⟩ := (t₀).band_comparison target source h a.windows p.time
    (floor_pos s.regular.zone.start p.time) g.pos (a.short.last.le.trans a.short.cut.le)
    k.1 k.2 a.pitches a.axis_time l
  refine ⟨fun i => Band.width L (z₀ i),(t₀).bandLoss D d z₀,top,bands,?_⟩
  intro i hi
  have b := target.steps.spacing
  have y := (t₀).positive b g.pos hi.le
  have e := (t₀).growing b g.pos (Nat.le_succ i) hi
  exact mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ y.le e _) (Weak.tail_mono v y e))
    (mul_nonneg u ((t₀).level (i+1)).sites_pos.le)

end MicroSlice.Parameters.Cutoffs.Sample

end KSVacuum.Haar.Forest.Rect.Mesh

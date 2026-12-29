import KSVacuum.CoverKernelCompactSample
import KSVacuum.CoverKernelCompactEvent
import KSVacuum.RegularUpperCompactCircle

/-!
# Common physical mass, discarded set and decoding at the second stop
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
variable {G : Entries} {S : ℝ} (g : a.Starts G S)
  (hN : 2 ≤ N) (hm : 1 < m)
local notation "z₀" => spacing m (firstPitch m N) (x/N)
local notation "ν₀" => fineLaw hN hm a.positive (le_refl 0)
  (Slices.micro_pos (N := N) p.time) 2 a.lift.inside

def capture : Fine N 2 a.lift.inside ≃ᵐ (a.frameRun.level 0).Links :=
  a.lift.record s.regular.zone (by decide : 2 ≤ 2) le_rfl p.rate p.small

def accept (r : ℝ) := a.capture ⁻¹' a.frameRun.passes z₀ r (a.short.j+1) le_rfl

theorem accept_measurable (r : ℝ) : MeasurableSet (a.accept r) :=
  a.capture.measurable (a.frameRun.passes_measurable _ _ _)

theorem rare :
    (ν₀).real (a.accept ρ)ᶜ ≤ (ν₀).real Set.univ * (p.loss X J ρ * s.z) :=
  a.lift.removed s.tight.zone a.lower a.upper (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)
    le_rfl p.rate p.small s.tight.ready p.active s.tight.gap s.tight.positive hN hm a.walk

def charge (G : Entries) (S : ℝ) :=
  a.frameRun.leadingScalar p.α p.A G z₀ (S * (a.frameRun.level 0).sites)

include g

theorem interval :
    (ν₀).real Set.univ ∈ Set.Icc (exp (a.charge G S - p.tracePrice X s.z))
      (exp (a.charge G S + p.tracePrice X s.z)) :=
  a.lift.mass_interval s.regular.zone a.lower a.upper (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 4) le_rfl p.rate p.small s.regular.ready p.active s.regular.gap
    s.regular.positive g s.regular.half hN hm

theorem action {r : ℝ} (b : p.Usable x₀ X J r s.z) (q : r ≤ 1)
    (e : p.weight X s.z r ≤ s.pathError) :
    ∃ f : Bands.Change ((a.descent_steps g b q).lawAt 0) ((ν₀).restrict (a.accept r))
        (a.charge G S) s.pathError, f.decode = a.capture.symm :=
  a.lift.raw_change b.zone a.lower a.upper (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)
    le_rfl p.rate p.small b.ready p.active hN hm (g.shrink q) e

end MicroSlice.Parameters.Cutoffs.Sample

end KSVacuum.Haar.Forest.Rect.Mesh

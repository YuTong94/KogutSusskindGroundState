import KSVacuum.CoverKernelCompactCapture
import KSVacuum.CoverKernelCompactPair
import KSVacuum.CoverKernelCompactBands

/-!
# Read the actual pair of gauge configurations through the central planes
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
local notation "e₀" => ends (hm := hm) hN a.positive
  (Slices.micro_pos (N := N) p.time) a.time (a.lift.duration a.positive)
  (a.accept_measurable ρ)

def observe (W : ℕ → ℕ) (y : a.frameRun.BandIndex W 0 → GroupQ) : Config N :=
  y ∘ Band.square N (W 0)

theorem observe_measurable (W : ℕ → ℕ) : Measurable (a.observe W) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem decode_pair (W : ℕ → ℕ) (y : (a.frameRun.level 0).Links) :
    (e₀).left (a.capture.symm y) = a.observe W (y ∘ a.frameRun.band W false 0) ∧
    (e₀).right (a.capture.symm y) = a.observe W (y ∘ a.frameRun.band W true 0) := by
  let T := 2*(a.k*m^(a.long.j-a.short.j))*firstPitch m N*m^a.short.j
  have et : T = 2*(a.lift.inside+1) := a.lift.flatten_count 2
  let : NeZero T := ⟨by omega⟩
  have d := MicroSlice.decoded_pair (N := N) et y
  exact ⟨d.1.trans (Band.square_eq (T := T) false (W 0) y).symm,
    d.2.trans (Band.square_eq (T := T) true (W 0) y).symm⟩

end MicroSlice.Parameters.Cutoffs.Sample

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.CoverKernelMicroCompare
import KSVacuum.VarianceSymmetryPeriods
import KSVacuum.RootedJetGridInvariant

/-!
# A single microscopic list on the cover independent of all three periods
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms Perturbed.Variance.Roots
open Exhaustion hiding origin

variable {N M T N' M' T' j d L : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T']
  {r c R δ μ E ν D : ℝ} {K : ℕ → ℕ → ℝ}

/-- Every fixed spatial rectangle and temporal circle divides this
sequence eventually, including noncommensurate input periods. -/
def side (i : ℕ) := 4 * (i+1).factorial

instance side_neZero (i : ℕ) : NeZero (side i) :=
  ⟨(Nat.mul_pos (by decide) (Nat.factorial_pos _)).ne'⟩

theorem side_fit (i : ℕ) : FitsWindow (side i) (side i) (side i) i := by
  have b := Nat.self_le_factorial (i+1)
  unfold FitsWindow side
  omega

theorem side_tiles : ∀ᶠ i in atTop, ParentTiling N M T (side i) (side i) (side i) := by
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop T]
    with i f g h
  exact ⟨dvd_mul_of_dvd_right (Nat.dvd_factorial (NeZero.pos _) (Nat.le_succ_of_le f)) _,
    dvd_mul_of_dvd_right (Nat.dvd_factorial (NeZero.pos _) (Nat.le_succ_of_le g)) _,
    dvd_mul_of_dvd_right (Nat.dvd_factorial (NeZero.pos _) (Nat.le_succ_of_le h)) _⟩

def sequence (r c : ℝ) (i : ℕ) := jets (side i) (side i) (side i) r c i

def constants (r c : ℝ) (j i : ℕ) := anchor (side i) (side i) (side i) r c j

def entries (r c : ℝ) := limitEntries atTop (sequence r c)

def constant (r c : ℝ) (j : ℕ) := limUnder atTop (constants r c j)

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

theorem comparisons (fit : FitsWindow N M T L) (hj : j < 4) :
    PeriodComparisons atTop id (sequence r c) (constants r c j)
      (jets N M T r c L) (anchor N M T r c j) L (tensorRate μ)
      (tensorPrice 1 R δ μ E K) (replicationRate μ ν) (replicationPrice 1 R δ E D K) D := by
  refine ⟨tendsto_id,Eventually.of_forall (fun i => h.bounded (side_fit i)),?_,?_,?_,?_⟩
  · apply Eventually.of_forall
    intro i
    filter_upwards [side_tiles (N := side i) (M := side i) (T := side i),
      eventually_ge_atTop i] with k g a
    exact h.jets_compare g (side_fit i) a
  · apply Eventually.of_forall
    intro i
    filter_upwards [side_tiles (N := side i) (M := side i) (T := side i)] with k g
    exact h.anchor_compare hj g (side_fit i)
  · filter_upwards [side_tiles (N := N) (M := M) (T := T),eventually_ge_atTop L] with i g a
    exact h.jets_compare g fit a
  filter_upwards [side_tiles (N := N) (M := M) (T := T)] with i g
  exact h.anchor_compare hj g fit

theorem cover :
    BoundedEntries (entries r c) (tensorRate μ) (tensorPrice 1 R δ μ E K) :=
  (h.comparisons (side_fit 0) (by decide : 0 < 4)).bounded
    (replicationRate_pos h.rate h.crossRate)

theorem invariant {X Y : ℕ} [NeZero X] [NeZero Y] {B β : ℝ} (V : GridLevel X Y c B β) :
    V.Invariant (entries r c) :=
  ⟨h.cover.classical,h.cover.lower,h.cover.slots,RepeatingOutputs.limit
    (Eventually.of_forall fun i => h.repeats i V.N V.M 1)⟩

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

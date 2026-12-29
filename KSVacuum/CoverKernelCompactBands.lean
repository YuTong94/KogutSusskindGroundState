import KSVacuum.CoarseFrameBandSquare
import KSVacuum.CoverKernelCompactStage

/-!
# Common indexing of the two bands at every physical level
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open ProbabilityTheory Set
open scoped ProbabilityTheory

namespace GridRun
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β : ℝ}
  {i j : ℕ} {scale : ℕ → ℝ} {ρ : ℝ}
variable (t : GridRun X Y c B β n) (W : ℕ → ℕ)

abbrev BandIndex (i : ℕ) := Band.Index (t.level i).N (t.level i).M (W i)

def band (a : Bool) (i : ℕ) : t.BandIndex W i → t.Edges i :=
  Band.read (t.level i).N (t.level i).M (t.level i).T (W i) a

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh

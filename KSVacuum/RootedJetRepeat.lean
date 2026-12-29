import KSVacuum.CoverKernelMultiple
import KSVacuum.RootedJetRecursion
import KSVacuum.VarianceRootDeckTensors

/-!
# Restriction to earlier entries and repetition on a larger cell
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
variable {N M T r : ℕ} {F : Coefficient r} {G : Entries}

theorem RepeatingEntry.multiply (a : RepeatingEntry N M T F) (u : ℕ) :
    RepeatingEntry (N*u) (M*u) (T*u) F := by
  exact a.tiled ⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..⟩

theorem RepeatingOutputs.truncate (a : RepeatingOutputs N M T G) (j d : ℕ) :
    RepeatingOutputs N M T (lowerEntries j d G) := by
  intro i hi l
  rw [lowerEntries]
  split
  · exact a i hi l
  exact fun _ _ _ => rfl

end KSVacuum.Haar.Forest.Rect.Mesh

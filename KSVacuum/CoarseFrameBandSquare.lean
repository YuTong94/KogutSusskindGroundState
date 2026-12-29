import KSVacuum.CoarseFrameBandRead
import KSVacuum.MicroHeatSquare
import KSVacuum.RegularUpperSlice

/-!
# Extraction of the physical square-lattice configurations from the two readouts
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Physical.PW.Micro

def square (N r : ℕ) [NeZero N] (e : Haar.Edge N) : Index N N r :=
  middle r (((spatialEdgeEquiv N).symm e).1,MicroSlice.axis ((spatialEdgeEquiv N).symm e).2)

theorem square_eq {N T : ℕ} [NeZero N] (a : Bool) (r : ℕ) (U : Edge N N T → GroupQ) :
    (U ∘ read N N T r a) ∘ square N r =
      MicroSlice.plane U (center T a) ∘ (spatialEdgeEquiv N).symm := by
  funext i
  simp only [Function.comp_apply,square,read_middle]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh.Band

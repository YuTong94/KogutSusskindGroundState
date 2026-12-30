import KSVacuum.WeakMaxwellSeam
import KSVacuum.WeakQuotientClock
import KSVacuum.RectGaugeTurn

/-!
# The temporal seam in the real three-colour coordinates of the quotient section
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval Weak.TerminalChart
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]

def seamAction (Ω : GroupQ) (i : Fin S) :=
  (Rect.Mesh.turn (Weak.TerminalChart.seam Ω i)).toLinearMap

theorem colour_turn (g : GroupQ) (x : Atlas.Color) :
    Atlas.embed (Rect.Mesh.turn g x) = Oscillator.Colour.turn g (Atlas.embed x) := by
  rw [Rect.Mesh.turn_embed]
  change reprQ g * Atlas.embed x * (reprQ g)⁻¹ = reprQ g * Atlas.embed x * star (reprQ g)
  exact congrArg (fun z => reprQ g * Atlas.embed x * z) (Unitary.coe_inv g).symm

omit [NeZero S] in
theorem seam_embed (Ω : GroupQ) (i : Fin S) (x : Atlas.Color) :
    Atlas.embed (seamAction Ω i x) = spin Ω i (Atlas.embed x) :=
  colour_turn _ _

theorem turn_id : (Rect.Mesh.turn 1).toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Rect.Mesh.embed_injective
  exact (colour_turn 1 x).trans (turn_one _)

end KSVacuum.QuotientVolume.Torus

import KSVacuum.CoarseFrameBandDecode
import KSVacuum.CoverKernelCompactLocal

/-!
# The two readouts on a conditional retained stage
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Neumann MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ z S W W' : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridMove


variable {h : GridMove U V} {r R pad : ℕ} {x y u : V.Links} {cost : ℝ}
  (target : h.HistoryStep α A 1 z G F S W)
  (source : h.HistoryStep α A ρ z G F S W')

theorem straight_count (s : ∀ t, h.P.time.axis.t t = t*h.k) : U.T = V.T*h.k := by
  have a := h.P.time.periodic.knot 0
  simp only [s,zero_add,zero_mul] at a
  exact_mod_cast a.symm

/-- Actual retained measures are used on both sides. The second source
law can be chosen independently in the two-band chart. -/
def conditional (r : ℕ) (x u : V.Links) :
    Bands.Stage U.Links (Band.Index U.N U.M r → GroupQ) where
  target := (target.reference u).restrict (U.good 1 z)
  source := (source.reference x).restrict (U.good ρ z)
  left := Band.observe U.N U.M U.T r false
  right := Band.observe U.N U.M U.T r true
  ml := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  mr := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  regular := U.good 1 z
  strict := U.good ρ z
  mreg := (U.good_closed 1 z).measurableSet
  support := ae_restrict_mem (U.good_closed 1 z).measurableSet
  support' := ae_restrict_mem (U.good_closed ρ z).measurableSet

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

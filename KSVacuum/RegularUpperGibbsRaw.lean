import KSVacuum.RegularUpperGibbsRun

/-!
# The original unclamped Haar fiber gives the same retained measure
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ z S W : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridMove

variable {h : GridMove U V} (r : h.HistoryStep α A ρ z G F S W)
  {y : V.Links} {D : Neumann.Box h.P.Scalar} {Q : Neumann.Potential h.P.Scalar}

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian
attribute [local irreducible] cubeRadius freeRadius chargeWidth gridJetRate rootJetBudget

include r

/-- The clamp only chooses a globally measurable representative off the chart.
On the support of the source law the original reconstruction is exact. -/
theorem HistoryStep.gibbs_raw (a : y ∈ V.good ρ (h.k*z)) (hz : 0 < z)
    (d : D.carrier = h.fullCube α A)
    (e : Set.EqOn Q.U (h.P.effective h.w U.D G z y) D.carrier) :
    let ν := ((D.law (z⁻¹ • Q.U)).restrict (h.P.tube h.w y (threshold ρ z))).prod
      (product probability h.P.Internal)
    AEMeasurable (Band.field h.P h.w y) ν ∧
      ν.map (Band.field h.P h.w y) = (r.reference y).restrict (U.good ρ z) := by
  intro ν
  have mp := r.gibbs_retained a hz d e
  have t : Band.localField h.P h.w y =ᵐ[ν] Band.field h.P h.w y := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (r.law_core (D := D) (Q := Q) a)] with u hu
    exact Band.localField_eq h.P h.w y u hu
  exact ⟨mp.measurable.aemeasurable.congr t,(Measure.map_congr t).symm.trans mp.map_eq⟩

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

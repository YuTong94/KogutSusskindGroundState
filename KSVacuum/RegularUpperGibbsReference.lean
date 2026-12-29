import KSVacuum.RegularUpperGibbsTest
import KSVacuum.CoarseFrameBandCore

/-!
# The full descending draw is the reconstructed scalar Gibbs law times independent gauges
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

theorem HistoryStep.gibbs_integral (a : y ∈ V.good ρ (h.k*z)) (hz : 0 < z)
    (d : D.carrier = h.fullCube α A)
    (e : Set.EqOn Q.U (h.P.effective h.w U.D G z y) D.carrier)
    {φ : U.Links → ℝ≥0∞} (m : Measurable φ) :
    (∫⁻ u, φ (Band.localField h.P h.w y u)
      ∂(D.law (z⁻¹ • Q.U)).prod (product probability h.P.Internal)) =
      ∫⁻ x, φ x ∂r.reference y := by
  have b : Measurable (fun u => φ (Band.localField h.P h.w y u)) :=
    m.comp (Band.localField_cont h.P h.w (r.domain a)).measurable
  have nf := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (r.fullMass_pos a)).ne'
  rw [lintegral_prod_symm' _ b,r.reference_test a m,
    r.fullSlice_iterated a (φ := fun x => U.weight G z x * φ x) (r.measurable.mul m),
    ← lintegral_const_mul' _ _ nf]
  apply lintegral_congr
  intro H
  have j : Measurable (fun x => φ (Band.localField h.P h.w y (x,H))) :=
    b.comp measurable_prodMk_right
  rw [r.gibbs_test a hz d e j]
  apply congrArg ((ENNReal.ofReal (h.fullMass α A z G y))⁻¹ * ·)
  apply setLIntegral_congr_fun h.cube_compact.measurableSet
  intro x hx
  have c := r.full_integrand a (H,⟨x,hx⟩)
  dsimp only at c ⊢
  rw [Band.localField_eq h.P h.w y (x,H) (cube_core (h := h) hx),← c,mul_assoc]
  rfl

theorem HistoryStep.gibbs_reference (a : y ∈ V.good ρ (h.k*z)) (hz : 0 < z)
    (d : D.carrier = h.fullCube α A)
    (e : Set.EqOn Q.U (h.P.effective h.w U.D G z y) D.carrier) :
    MeasurePreserving (Band.localField h.P h.w y)
      ((D.law (z⁻¹ • Q.U)).prod (product probability h.P.Internal)) (r.reference y) := by
  have m := (Band.localField_cont h.P h.w (r.domain a)).measurable
  refine ⟨m,?_⟩
  ext T t
  rw [← lintegral_indicator_one t,← lintegral_indicator_one t (μ := r.reference y),
    lintegral_map (measurable_one.indicator t) m]
  exact r.gibbs_integral a hz d e (measurable_one.indicator t)

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

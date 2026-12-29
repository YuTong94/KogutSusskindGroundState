import KSVacuum.RegularUpperGibbsEnergy

/-!
# Normalized Gibbs tests as full-cube integrals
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

theorem HistoryStep.gibbs_test (a : y ∈ V.good ρ (h.k*z)) (hz : 0 < z)
    (d : D.carrier = h.fullCube α A)
    (e : Set.EqOn Q.U (h.P.effective h.w U.D G z y) D.carrier)
    {φ : (h.P.Scalar → ℝ) → ℝ≥0∞} (m : Measurable φ) :
    (∫⁻ x, φ x ∂D.law (z⁻¹ • Q.U)) =
      (ENNReal.ofReal (h.fullMass α A z G y))⁻¹ * ∫⁻ x in h.fullCube α A,
        ENNReal.ofReal (h.P.scalarIntegrand U.D G z y h.w x) * φ x ∂MeasureTheory.volume := by
  let f := Neumann.boltz (z⁻¹ • Q.U)
  have mass : (∫ x, f x ∂D.μ) = h.fullMass α A z G y :=
    gibbs_mass (h := h) hz d e
  have mp := r.fullMass_pos a
  have nf := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr mp).ne'
  have b : Measurable (fun x => ENNReal.ofReal (f x / ∫ u, f u ∂D.μ)) :=
    (f.continuous.div_const _).measurable.ennreal_ofReal
  change (∫⁻ x, φ x ∂D.μ.withDensity
    (fun v => ENNReal.ofReal (f v / ∫ u, f u ∂D.μ))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ b m,
    ← lintegral_const_mul' _ _ nf]
  change (∫⁻ x, ENNReal.ofReal (f x / ∫ u, f u ∂D.μ) * φ x ∂D.μ) = _
  rw [mass,Neumann.Box.μ,← d]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro x hx
  have c : f x = h.P.scalarIntegrand U.D G z y h.w x :=
    gibbs_point (h := h) hz x (e hx)
  dsimp only
  rw [c,ENNReal.ofReal_div_of_pos mp,div_eq_mul_inv]
  ac_rfl

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

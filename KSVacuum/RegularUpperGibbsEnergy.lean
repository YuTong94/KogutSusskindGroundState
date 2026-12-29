import KSVacuum.RegularUpperGibbsCube

/-!
# Identification of the scalar integrand with the Neumann density on the actual cube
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

theorem gibbs_point (hz : 0 < z) (x : h.P.Scalar → ℝ)
    (e : Q.U x = h.P.effective h.w U.D G z y x) :
    exp (-(z⁻¹ • Q.U : Neumann.Fn h.P.Scalar) x) =
      h.P.scalarIntegrand U.D G z y h.w x := by
  change exp (-(z⁻¹ * Q.U x)) = _
  rw [e,h.P.effective_eq hz.ne',scalarIntegrand,h.P.lower_terms]
  congr 1
  unfold supplement logVolume logJac
  field_simp
  ring

theorem gibbs_mass (hz : 0 < z) (d : D.carrier = h.fullCube α A)
    (e : Set.EqOn Q.U (h.P.effective h.w U.D G z y) D.carrier) :
    (∫ x, exp (-(z⁻¹ • Q.U : Neumann.Fn h.P.Scalar) x) ∂D.μ) = h.fullMass α A z G y := by
  unfold Neumann.Box.μ fullMass
  rw [← d]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx =>
    gibbs_point (h := h) hz x (e hx)

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

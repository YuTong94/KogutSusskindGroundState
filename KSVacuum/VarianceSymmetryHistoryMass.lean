import KSVacuum.VarianceSymmetryHistorySample

/-!
# The actual full-cube weight and its positive normalizing integral
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridMove
variable {h : GridMove U V} (r : h.HistoryStep α A ρ z G F S W)
  {φ : U.Links → ℝ≥0∞} {ψ : V.Links → ℝ≥0∞}
  {x : U.Links} {y : V.Links}

open Set
attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian
attribute [local irreducible] cubeRadius freeRadius chargeWidth gridJetRate rootJetBudget

include r

theorem HistoryStep.full_integrand (a : y ∈ V.good ρ (h.k*z)) (u : h.Draw α A) :
    h.sampleJac y u * U.weight G z (h.sample y u) =
      ENNReal.ofReal (h.P.scalarIntegrand U.D G z y h.w u.2.val) := by
  have p := h.P.sheet_positive h.w (r.draw_domain a u)
  rw [sampleJac,sample,from_fields,r.invariant _ _,scalarIntegrand,
    h.P.integrand y h.w _ G U.D z p,ENNReal.ofReal_mul p.le]
  rfl

theorem HistoryStep.fullSlice_mass (a : y ∈ V.good ρ (h.k*z)) :
    h.fullSlice α A y (U.weight G z) = ENNReal.ofReal (h.fullMass α A z G y) := by
  have b : IntegrableOn (h.P.scalarIntegrand U.D G z y h.w) (h.fullCube α A) := by
    by_contra d
    exact (r.fullMass_pos a).ne' (integral_undef d)
  rw [r.fullSlice_iterated a r.measurable,fullMass,
    ofReal_integral_eq_lintegral_ofReal b (Eventually.of_forall fun _ => (exp_pos _).le)]
  have w (H : h.P.Internal → GroupQ) :
      (∫⁻ u in h.fullCube α A,
        ENNReal.ofReal (h.P.jacobi h.w.star h.P.pivot h.P.origin (y,h.P.bundle u)) *
        U.weight G z (h.P.fiber H h.w.star h.P.pivot h.P.origin (y,h.P.bundle u))
        ∂MeasureTheory.volume) =
      ∫⁻ u in h.fullCube α A, ENNReal.ofReal (h.P.scalarIntegrand U.D G z y h.w u)
        ∂MeasureTheory.volume :=
    setLIntegral_congr_fun h.cube_compact.measurableSet fun u e => r.full_integrand a (H,⟨u,e⟩)
  simp_rw [w]
  simp

theorem HistoryStep.fullMass_measurable :
    Measurable (fun y : V.good ρ (h.k*z) => h.fullMass α A z G y.val) := by
  have e : (fun y : V.good ρ (h.k*z) => h.fullMass α A z G y.val) = fun y =>
      (h.fullSlice α A y.val (U.weight G z)).toReal := by
    funext y
    rw [r.fullSlice_mass y.property,ENNReal.toReal_ofReal (r.fullMass_pos y.property).le]
  rw [e]
  exact (r.fullSlice_measurable r.measurable).ennreal_toReal

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

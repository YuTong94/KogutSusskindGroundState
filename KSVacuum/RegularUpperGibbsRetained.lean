import KSVacuum.RegularUpperGibbsReference

/-!
# Restriction of the Gibbs reconstruction to a passing child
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

theorem HistoryStep.localField_pass (x : h.P.Scalar → ℝ) (H : h.P.Internal → GroupQ)
    (b : x ∈ h.fullCube α A) :
    x ∈ h.P.tube h.w y (threshold ρ z) ↔ Band.localField h.P h.w y (x,H) ∈ U.good ρ z := by
  have b₀ := h.P.bundle_cube h.w r.inside b
  obtain ⟨p,q⟩ := r.childAngle
  change _ ↔ Round (Band.localField h.P h.w y (x,H)) _
  rw [h.P.tube_round y h.w p q,and_iff_right b₀,
    Band.localField_eq h.P h.w y (x,H) (cube_core (h := h) b),Band.field,from_fields,
    round_iff _ p q,round_iff _ p q,curvature_frame]

theorem HistoryStep.gibbs_retained (a : y ∈ V.good ρ (h.k*z)) (hz : 0 < z)
    (d : D.carrier = h.fullCube α A)
    (e : Set.EqOn Q.U (h.P.effective h.w U.D G z y) D.carrier) :
    MeasurePreserving (Band.localField h.P h.w y)
      (((D.law (z⁻¹ • Q.U)).restrict (h.P.tube h.w y (threshold ρ z))).prod
        (product probability h.P.Internal)) ((r.reference y).restrict (U.good ρ z)) := by
  have mp := r.gibbs_reference a hz d e
  refine ⟨mp.measurable,?_⟩
  rw [← mp.map_eq,Measure.restrict_map mp.measurable (U.good_closed ρ z).measurableSet,
    Measure.restrict_prod_eq_prod_univ]
  apply congrArg (Measure.map (Band.localField h.P h.w y))
  apply Measure.restrict_congr_set
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (D.mem (z⁻¹ • Q.U))] with u hu
  rw [d] at hu
  change (u.1 ∈ h.P.tube h.w y (threshold ρ z) ∧ u.2 ∈ Set.univ) ↔
    Band.localField h.P h.w y u ∈ U.good ρ z
  rw [and_iff_left (Set.mem_univ _)]
  exact r.localField_pass u.1 u.2 hu

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

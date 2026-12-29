import KSVacuum.VarianceSymmetryHistoryCube

/-!
# Borel tests and the iterated integral on full-cube draws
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

theorem HistoryStep.sample_continuous {Z : Type} [TopologicalSpace Z]
    {v : Z → V.Links} {u : Z → h.Draw α A} (a : Continuous v) (b : Continuous u)
    (d : ∀ i, v i ∈ V.good ρ (h.k*z)) :
    Continuous (fun i => h.sample (v i) (u i)) ∧
      Continuous (fun i => h.sampleJac (v i) (u i)) := by
  have f := h.P.bundle.continuous.comp (continuous_subtypeVal.comp b.snd)
  have c (i) := r.domain (d i)
  have t (i) := (r.draw_domain (d i) (u i)).2
  exact ⟨h.P.fiber_param h.w a f c t b.fst,
    ENNReal.continuous_ofReal.comp (h.P.jacobi_param h.w a f c t)⟩

theorem HistoryStep.draw_measurable (a : y ∈ V.good ρ (h.k*z)) :
    Measurable (fun u : h.Draw α A => h.sample y u) ∧
      Measurable (fun u : h.Draw α A => h.sampleJac y u) := by
  have q := r.sample_continuous (Z := h.Draw α A) continuous_const continuous_id (fun _ => a)
  exact ⟨q.1.measurable,q.2.measurable⟩

theorem HistoryStep.fullSlice_measurable (m : Measurable φ) :
    Measurable (fun y : V.good ρ (h.k*z) => h.fullSlice α A y.val φ) := by
  let : IsFiniteMeasure (h.drawMeasure α A) := h.drawMeasure_finite
  let : OpensMeasurableSpace (V.good ρ (h.k*z) × h.Draw α A) := Prod.opensMeasurableSpace
  have q := r.sample_continuous (Z := V.good ρ (h.k*z) × h.Draw α A)
    (continuous_subtypeVal.comp continuous_fst) continuous_snd (fun i => i.1.property)
  exact (q.2.measurable.mul (m.comp q.1.measurable)).lintegral_prod_right'
    (ν := h.drawMeasure α A)

theorem HistoryStep.fullSlice_iterated (a : y ∈ V.good ρ (h.k*z)) (m : Measurable φ) :
    h.fullSlice α A y φ = ∫⁻ H, ∫⁻ u in h.fullCube α A,
      ENNReal.ofReal (h.P.jacobi h.w.star h.P.pivot h.P.origin (y,h.P.bundle u)) *
      φ (h.P.fiber H h.w.star h.P.pivot h.P.origin (y,h.P.bundle u))
      ∂MeasureTheory.volume ∂product probability h.P.Internal := by
  let : IsFiniteMeasure (h.cubeMeasure α A) := h.cubeMeasure_finite
  have q := r.draw_measurable a
  unfold fullSlice drawMeasure
  rw [lintegral_prod (fun u : h.Draw α A => h.sampleJac y u * φ (h.sample y u))
    ((q.2.mul (m.comp q.1)).aemeasurable)]
  apply lintegral_congr
  intro H
  exact lintegral_subtype_comap (μ := MeasureTheory.volume) (s := h.fullCube α A)
    h.cube_compact.measurableSet (fun u =>
      ENNReal.ofReal (h.P.jacobi h.w.star h.P.pivot h.P.origin (y,h.P.bundle u)) *
      φ (h.P.fiber H h.w.star h.P.pivot h.P.origin (y,h.P.bundle u)))

theorem HistoryStep.fullMass_pos (a : y ∈ V.good ρ (h.k*z)) : 0 < h.fullMass α A z G y :=
  (r.prediction y a).2.2.2.2.1

theorem HistoryStep.fullMass_log (a : y ∈ V.good ρ (h.k*z)) :
    |log (h.fullMass α A z G y) - (S-V.energy F (h.k*z) y)| ≤ expense U z W :=
  (r.prediction y a).2.2.2.2.2.2

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

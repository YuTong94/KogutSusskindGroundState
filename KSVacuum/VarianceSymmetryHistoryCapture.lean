import KSVacuum.VarianceSymmetryHistorySample

/-!
# The full cube captures every regular child on its unique reconstructed branch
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

theorem HistoryStep.capture (a : y ∈ V.good ρ (h.k*z)) (H : h.P.Internal → GroupQ)
    {u : h.P.Scalar → ℝ} (e : h.P.bundle u ∈ coords h.w.free h.P.Residual)
    (d : h.P.fiber H h.w.star h.P.pivot h.P.origin (y,h.P.bundle u) ∈ U.good ρ z) :
    u ∈ h.fullCube α A := by
  obtain ⟨v,b⟩ := r.sample_covers d
  rw [h.P.fiber_block H h.w.star h.P.pivot h.P.origin (h.P.domain_fits h.w)
    (z := (y,h.P.bundle u)) ⟨r.domain a,e⟩] at b
  have f := (r.sample_recovers a v).symm.trans
    ((congrArg (h.P.inverseData h.P.origin) b).trans
      (h.P.sheet_back H h.w (z := (y,h.P.bundle u)) ⟨r.domain a,e⟩))
  have g := congrArg Prod.snd (congrArg Prod.snd f)
  have i : v.2.val = u := congrArg h.P.unbundle g
  rw [← i]
  exact v.2.property

theorem HistoryStep.promote_full (a : y ∈ V.good ρ (h.k*z)) (m : Measurable φ) :
    h.promote ρ z φ y = h.fullSlice α A y ((U.good ρ z).indicator φ) := by
  have m' := m.indicator (U.good_closed ρ z).measurableSet
  have d (x : U.Links) (q : ¬ Curvature x h.w.child) : (U.good ρ z).indicator φ x = 0 :=
    indicator_of_notMem (fun t => q (r.child_domain t)) _
  rw [promote_apply a,h.P.slice_probe h.w y m' (r.domain a),r.fullSlice_iterated a m']
  apply lintegral_congr
  intro H
  rw [← h.P.probe_eq h.w y H d (r.domain a),← h.P.bundle_volume.setLIntegral_comp_preimage_emb
    h.P.unbundle.symm.measurableEmbedding]
  have s : h.fullCube α A ⊆ h.P.unbundle.symm ⁻¹' coords h.w.free h.P.Residual :=
    fun _ g => h.P.bundle_cube h.w r.inside g
  rw [← Set.inter_eq_left.mpr s,← setLIntegral_indicator h.cube_compact.measurableSet]
  apply setLIntegral_congr_fun (h.P.unbundle.symm.measurable (coords_open _ _).measurableSet)
  intro u e
  by_cases w : u ∈ h.fullCube α A
  · rw [indicator_of_mem w]
    rfl
  have t : h.P.fiber H h.w.star h.P.pivot h.P.origin (y,h.P.bundle u) ∉ U.good ρ z :=
    fun b => w (r.capture a H e b)
  rw [indicator_of_notMem w]
  exact (congrArg (_ * ·) (indicator_of_notMem t φ)).trans (mul_zero _)

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

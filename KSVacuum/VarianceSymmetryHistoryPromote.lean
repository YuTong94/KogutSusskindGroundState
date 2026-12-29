import KSVacuum.VarianceSymmetryHistoryStep

/-!
# Borel propagation of a density through one tested blocking map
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

def promote (h : GridMove U V) (ρ z : ℝ) (φ : U.Links → ℝ≥0∞) :=
  (V.good ρ (h.k*z)).indicator
    (fun y => h.P.slice h.w y ((U.good ρ z).indicator φ))

theorem promote_apply (a : y ∈ V.good ρ (h.k*z)) :
    h.promote ρ z φ y = h.P.slice h.w y ((U.good ρ z).indicator φ) :=
  indicator_of_mem a _

theorem promote_outside (a : y ∉ V.good ρ (h.k*z)) : h.promote ρ z φ y = 0 :=
  indicator_of_notMem a _

include r

theorem HistoryStep.domain (a : y ∈ V.good ρ (h.k*z)) : Curvature y h.w.parent :=
  (Round.chordal a).mono r.parent.le

theorem HistoryStep.child_eq :
    U.good ρ z = regular U.N U.M U.T (chord (threshold ρ z)) :=
  Set.ext fun x => round_iff x r.childAngle.1 r.childAngle.2

theorem HistoryStep.child_domain (a : x ∈ U.good ρ z) : Curvature x h.w.child := by
  rw [r.child_eq] at a
  exact Curvature.mono a r.child.le

theorem HistoryStep.promote_measurable (m : Measurable φ) :
    Measurable (h.promote ρ z φ) := by
  let : IsFiniteMeasure (h.P.sliceLaw h.w) := h.P.sliceLaw_finite h.w
  let Y₀ := V.good ρ (h.k*z)
  have q : MeasurableSet Y₀ := (V.good_closed _ _).measurableSet
  refine measurable_of_restrict_of_restrict_compl q ?_ ?_
  · let B (z : Y₀ × h.P.CompactFiber h.w) := z.1.val
    have a : Continuous B := continuous_subtypeVal.comp continuous_fst
    have c (z) : Curvature (B z) h.w.parent := r.domain z.1.property
    have f := m.indicator (U.good_closed ρ z).measurableSet
    let : OpensMeasurableSpace (Y₀ × h.P.CompactFiber h.w) := Prod.opensMeasurableSpace
    have n := (ENNReal.continuous_coe.comp (h.P.weight_cont h.w a continuous_snd c)).measurable.mul
      (f.comp (h.P.point_cont h.w a continuous_snd c).measurable)
    have e : Y₀.domRestrict (h.promote ρ z φ) = fun y =>
        h.P.slice h.w y.val ((U.good ρ z).indicator φ) :=
      funext fun y => promote_apply y.property
    rw [e]
    exact n.lintegral_prod_right' (ν := h.P.sliceLaw h.w)
  have e : Y₀ᶜ.domRestrict (h.promote ρ z φ) = fun _ => 0 :=
    funext fun y => promote_outside y.property
  rw [e]
  exact measurable_const

theorem HistoryStep.promote_test (m : Measurable φ) (a : Measurable ψ) (p : ∀ y, ψ y ≠ ⊤) :
    (∫⁻ x, (V.good ρ (h.k*z)).indicator ψ (h.P.block x) * (U.good ρ z).indicator φ x ∂U.haar) =
      ∫⁻ y, ψ y * h.promote ρ z φ y ∂V.haar := by
  have d (x : U.Links) (q : ¬ Curvature x h.w.child) : (U.good ρ z).indicator φ x = 0 :=
    indicator_of_notMem (fun t => q (r.child_domain t)) _
  have s := (V.good_closed ρ (h.k*z)).measurableSet
  have e (y : V.Links) : (V.good ρ (h.k*z)).indicator ψ y ≠ ⊤ := by
    by_cases q : y ∈ V.good ρ (h.k*z) <;> simp [q,p]
  have t := h.P.slice_test h.w (m.indicator (U.good_closed _ _).measurableSet) d
    (a.indicator s) e
  refine t.trans ?_
  let f (y : V.Links) := h.P.slice h.w y ((U.good ρ z).indicator φ)
  change (∫⁻ y in regular V.N V.M V.T h.w.parent,
      (V.good ρ (h.k*z)).indicator ψ y * f y ∂V.haar) =
    ∫⁻ y, ψ y * (V.good ρ (h.k*z)).indicator f y ∂V.haar
  simp_rw [← Set.indicator_mul_right _ ψ f,← Set.indicator_mul_left _ ψ f]
  have b : V.good ρ (h.k*z) ⊆ regular V.N V.M V.T h.w.parent := fun _ q => r.domain q
  rw [setLIntegral_indicator s,lintegral_indicator s,Set.inter_eq_left.mpr b]

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh

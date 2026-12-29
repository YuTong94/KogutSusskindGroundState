import KSVacuum.RectFiberDomain

/-!
# The normalized fiber formula with uniform volume-independent domains
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}
open scoped ENNReal
open Set
variable (w : Window k) {φ : (Edge N M T → GroupQ) → ℝ≥0∞}

theorem domain_along (h : Curvature B w.parent) :
    along (P.domain w) B = coords w.free P.Residual := by
  ext y
  exact and_iff_right h

theorem domain_empty (h : ¬Curvature B w.parent) :
    along (P.domain w) B = ∅ := by
  ext y
  exact iff_false_intro (fun q => h q.1)

theorem sheet_integral (f : Measurable φ) :
    (∫⁻ U in P.sheet w, φ U ∂product probability (Edge N M T)) =
      ∫⁻ H, ∫⁻ B in regular n m l w.parent, ∫⁻ y in coords w.free P.Residual,
        ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (B,y)) *
          φ (P.fiber H w.star P.pivot P.origin (B,y)) ∂volume
            ∂product probability (Edge n m l) ∂product probability P.Internal := by
  rw [sheet,P.full_integral _ _ _ w.box P.pivot_cont P.origin_cont.measurable
    (P.domain_meas w) (P.domain_fits w) f]
  apply lintegral_congr
  intro H
  rw [← lintegral_indicator (regular_closed _).measurableSet]
  apply lintegral_congr
  intro B
  by_cases h : B ∈ regular n m l w.parent
  · rw [indicator_of_mem h,P.domain_along B w h]
  rw [indicator_of_notMem h,P.domain_empty B w h,setLIntegral_empty]

end KSVacuum.Haar.Forest.Rect.Mesh

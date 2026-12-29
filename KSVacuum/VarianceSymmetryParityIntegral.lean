import KSVacuum.VarianceSymmetryParityProbe

/-!
# Compact conditional integrals agree with the full regular disintegration
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open MeasureTheory.Measure
open scoped ENNReal
variable {k N M T n m l : ℕ} {δ : ℝ} (P : Mesh k N M T n m l)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] (w : Window k)

open Set
variable (V : Edge n m l → GroupQ) (H : P.Internal → GroupQ)
  {f : (Edge N M T → GroupQ) → ℝ≥0∞} (hf : Measurable f)
  (d : ∀ U, ¬ Curvature U w.child → f U = 0)

include d in
theorem probe_eq (c : Curvature V w.parent) :
    (∫⁻ y in coords w.free P.Residual, ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (V,y)) *
      f (P.fiber H w.star P.pivot P.origin (V,y)) ∂MeasureTheory.volume) = P.probe w V H f := by
  let F (y : P.Residual → Color) := ENNReal.ofReal (P.jacobi w.star P.pivot P.origin (V,y)) *
    f (P.fiber H w.star P.pivot P.origin (V,y))
  refine Eq.trans ?_ (lintegral_subtype_comap (μ := MeasureTheory.volume)
    (P.compact_residual w).measurableSet F).symm
  rw [← inter_eq_left.mpr (P.residual_subset w),
    ← setLIntegral_indicator (P.compact_residual w).measurableSet]
  apply setLIntegral_congr_fun (coords_open _ _).measurableSet
  intro y hy
  by_cases a : y ∈ P.residualBall w
  · simp only [indicator_of_mem a,F]
  simp only [indicator_of_notMem a,d _ (fun h => a (P.residual_support w H V y c hy h)),mul_zero]

include hf

theorem slice_mass (c : Curvature V w.parent) (b : δ ≤ w.child) (v : Invariant f) :
    P.slice w V ((regular N M T δ).indicator f) = P.restrictedMass w f δ V := by
  have a (U : Edge N M T → GroupQ) (e : ¬Curvature U w.child) :
      (regular N M T δ).indicator f U = 0 :=
    indicator_of_notMem (fun m => e (Curvature.mono m b)) _
  rw [P.slice_probe w V (hf.indicator (regular_closed _).measurableSet) c]
  have t (H : P.Internal → GroupQ) :
      P.probe w V H ((regular N M T δ).indicator f) = P.restrictedMass w f δ V := by
    rw [← P.probe_eq w V H a c]
    simp only [from_fields,v.restrict δ _ _]
    exact P.good_integral V w c δ
  simp_rw [t]
  simp

include d

theorem slice_test {ψ : (Edge n m l → GroupQ) → ℝ≥0∞} (a : Measurable ψ) (p : ∀ V, ψ V ≠ ⊤) :
    (∫⁻ U, ψ (P.block U) * f U ∂product probability (Edge N M T)) =
      ∫⁻ V in regular n m l w.parent, ψ V * P.slice w V f ∂product probability (Edge n m l) := by
  have m : Measurable (fun U => ψ (P.block U) * f U) := (a.comp P.block_measurable).mul hf
  have e : (∫⁻ U, ψ (P.block U) * f U ∂product probability (Edge N M T)) =
      ∫⁻ U in P.sheet w, ψ (P.block U) * f U ∂product probability (Edge N M T) := by
    rw [← lintegral_indicator (P.sheet_meas w)]
    apply lintegral_congr
    intro U
    by_cases t : U ∈ P.sheet w
    · rw [indicator_of_mem t]
    rw [indicator_of_notMem t,d _ (fun h => t (P.covered w h)),mul_zero]
  rw [e,P.sheet_integral w m,← P.probe_swap w hf a p]
  apply lintegral_congr
  intro H
  apply setLIntegral_congr_fun (regular_closed _).measurableSet
  intro B h
  dsimp only
  rw [← P.probe_eq w B H d h,← lintegral_const_mul' _ _ (p B)]
  apply setLIntegral_congr_fun (coords_open _ _).measurableSet
  intro y hy
  dsimp only
  rw [P.fiber_block H w.star P.pivot P.origin (P.domain_fits w) (z := (B,y)) ⟨h,hy⟩,
    mul_left_comm]

end KSVacuum.Haar.Forest.Rect.Mesh

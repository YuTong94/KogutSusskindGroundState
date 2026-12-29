import KSVacuum.VarianceSymmetryParityUniqueness

/-!
# Equality of the two pointwise conditional laws on the regular set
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
variable (V : Edge n m l → GroupQ)
  {R : (Edge N M T → GroupQ) → Edge N M T → GroupQ}
  {χ : (Edge N M T → GroupQ) → ℝ≥0} (r : Continuous R) (u : Continuous χ)

def cutDensity (R : (Edge N M T → GroupQ) → Edge N M T → GroupQ)
    (χ : (Edge N M T → GroupQ) → ℝ≥0) (x : P.CompactFiber w) :=
  P.sliceWeight w V x * χ (R (P.slicePoint w V x))

def cutLaw (R : (Edge N M T → GroupQ) → Edge N M T → GroupQ)
    (χ : (Edge N M T → GroupQ) → ℝ≥0) :=
  ((P.sliceLaw w).withDensity fun x => ↑(P.cutDensity w V R χ x)).map (R ∘ P.slicePoint w V)

section Law

variable (c : Curvature V w.parent)
include r u c

theorem cutDensity_cont : Continuous (P.cutDensity w V R χ) := by
  have a : Continuous (P.sliceWeight w V) :=
    P.weight_cont w continuous_const continuous_id (fun _ => c)
  have b : Continuous (P.slicePoint w V) :=
    P.point_cont w continuous_const continuous_id (fun _ => c)
  exact a.mul (u.comp (r.comp b))

theorem cutLaw_finite : IsFiniteMeasure (P.cutLaw w V R χ) := by
  let : CompactSpace (P.residualBall w) := isCompact_iff_compactSpace.mp (P.compact_residual w)
  let : IsFiniteMeasure (P.sliceLaw w) := P.sliceLaw_finite w
  let : IsFiniteMeasure ((P.sliceLaw w).withDensity fun x => ↑(P.cutDensity w V R χ x)) :=
    isFiniteMeasure_withDensity (compact_test_finite _ (P.cutDensity_cont w V r u c)).ne
  unfold cutLaw
  infer_instance

theorem cutLaw_test {f : (Edge N M T → GroupQ) → ℝ≥0∞} (a : Measurable f) :
    (∫⁻ U, f U ∂P.cutLaw w V R χ) =
      P.slice w V (fun U => ↑(χ (R U)) * f (R U)) := by
  have b : Continuous (P.slicePoint w V) :=
    P.point_cont w continuous_const continuous_id (fun _ => c)
  have m := (r.comp b).measurable
  have c₁ : Measurable (fun x => (P.cutDensity w V R χ x : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp (P.cutDensity_cont w V r u c)).measurable
  have c₂ : Measurable (fun x => f ((R ∘ P.slicePoint w V) x)) := a.comp m
  rw [cutLaw,lintegral_map a m,lintegral_withDensity_eq_lintegral_mul _ c₁ c₂]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,cutDensity,ENNReal.coe_mul,Function.comp_apply,mul_assoc]

end Law

include u in
theorem cutLaw_next (d : ∀ U, ¬ Curvature U w.child → χ U = 0)
    (s : ∀ τ, P.time.axis.t τ = τ*k) {ε : ℝ}
    (h : Curvature V ε) (e : ε < w.parent) :
    P.cutLaw w (nextLayer 1 V) id χ = P.cutLaw w V (nextLayer k) χ := by
  have a := h.mono e.le
  have b := (next_curvature V 1).mpr a
  let : IsFiniteMeasure (P.cutLaw w (nextLayer 1 V) id χ) :=
    P.cutLaw_finite w _ continuous_id u b
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have m : Measurable (fun x => (f x : ℝ≥0∞)) := (ENNReal.continuous_coe.comp f.continuous).measurable
  rw [P.cutLaw_test w _ continuous_id u b m,P.cutLaw_test w _ (layer_cont k) u a m]
  have i := P.slice_next w V (u.mul f.continuous)
    (fun U t => by simp [d U t]) s h e
  simpa only [Pi.mul_apply,ENNReal.coe_mul,id_eq] using i

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.VarianceSymmetryParitySlice

/-!
# Measurable conditional tests and reordering the two Haar integrals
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

def probe (f : (Edge N M T → GroupQ) → ℝ≥0∞) :=
  ∫⁻ y : P.residualBall w, ↑(P.sliceWeight w V (H,y)) * f (P.slicePoint w V (H,y))
    ∂P.residualLaw w

include hf

theorem slice_probe (c : Curvature V w.parent) :
    P.slice w V f = ∫⁻ H, P.probe w V H f ∂product probability P.Internal := by
  let : IsFiniteMeasure (P.residualLaw w) := P.residualLaw_finite w
  have a : Continuous (P.sliceWeight w V) :=
    P.weight_cont w continuous_const continuous_id (fun _ => c)
  have b : Continuous (P.slicePoint w V) :=
    P.point_cont w continuous_const continuous_id (fun _ => c)
  exact lintegral_prod _ (((ENNReal.continuous_coe.comp a).measurable.mul
    (hf.comp b.measurable)).aemeasurable)

theorem probe_measurable :
    Measurable (fun z : (P.Internal → GroupQ) × regular n m l w.parent =>
      P.probe w z.2.val z.1 f) := by
  let : IsFiniteMeasure (P.residualLaw w) := P.residualLaw_finite w
  let : OpensMeasurableSpace (regular n m l w.parent) :=
    Subtype.opensMeasurableSpace (fun z => z ∈ regular n m l w.parent)
  let : OpensMeasurableSpace ((P.Internal → GroupQ) × regular n m l w.parent) :=
    Prod.opensMeasurableSpace
  let : OpensMeasurableSpace (((P.Internal → GroupQ) × regular n m l w.parent) ×
      P.residualBall w) := Prod.opensMeasurableSpace
  let B (z : ((P.Internal → GroupQ) × regular n m l w.parent) × P.residualBall w) := z.1.2.val
  let x (z : ((P.Internal → GroupQ) × regular n m l w.parent) × P.residualBall w) : P.CompactFiber w := (z.1.1,z.2)
  have a : Continuous B := continuous_subtypeVal.comp continuous_fst.snd
  have b : Continuous x := continuous_fst.fst.prodMk continuous_snd
  have c (z) : Curvature (B z) w.parent := z.1.2.property
  have t := (ENNReal.continuous_coe.comp (P.weight_cont w a b c)).measurable.mul
    (hf.comp (P.point_cont w a b c).measurable)
  exact t.lintegral_prod_right' (ν := P.residualLaw w)

theorem probe_swap {ψ : (Edge n m l → GroupQ) → ℝ≥0∞} (a : Measurable ψ) (p : ∀ V, ψ V ≠ ⊤) :
    (∫⁻ H, ∫⁻ V in regular n m l w.parent, ψ V * P.probe w V H f
      ∂product probability (Edge n m l) ∂product probability P.Internal) =
    ∫⁻ V in regular n m l w.parent, ψ V * P.slice w V f ∂product probability (Edge n m l) := by
  let ν := (product probability (Edge n m l)).comap
    (Subtype.val : regular n m l w.parent → Edge n m l → GroupQ)
  have s : MeasurableSet (regular n m l w.parent) := (regular_closed _).measurableSet
  let : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [comap_subtypeVal_apply s]
    exact measure_lt_top _ _
  let g (H : P.Internal → GroupQ) (V : regular n m l w.parent) := ψ V * P.probe w V H f
  have m : Measurable (Function.uncurry g) :=
    (a.comp (measurable_subtypeVal.comp measurable_snd)).mul (P.probe_measurable w hf)
  calc
    _ = ∫⁻ H, ∫⁻ V, g H V ∂ν ∂product probability P.Internal :=
      lintegral_congr fun _ => (lintegral_subtype_comap s _).symm
    _ = ∫⁻ V, ∫⁻ H, g H V ∂product probability P.Internal ∂ν :=
      lintegral_lintegral_swap m.aemeasurable
    _ = _ := by
      rw [← lintegral_subtype_comap s]
      apply lintegral_congr
      intro V
      rw [P.slice_probe w V hf V.property,← lintegral_const_mul' _ _ (p V)]

end KSVacuum.Haar.Forest.Rect.Mesh

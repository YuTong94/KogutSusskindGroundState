import KSVacuum.VarianceSymmetryParityMeasure
import KSVacuum.VarianceSymmetryParityContinuous
import KSVacuum.VarianceSymmetryParityCutoff

/-!
# Compact fibers for testing the regular conditional laws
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

abbrev CompactFiber := (P.Internal → GroupQ) × P.residualBall w

def residualLaw : Measure (P.residualBall w) := MeasureTheory.volume.comap Subtype.val

def sliceLaw : Measure (P.CompactFiber w) :=
  (product probability P.Internal).prod (P.residualLaw w)

theorem compact_residual : IsCompact (P.residualBall w) := isCompact_closedBall _ _

theorem residualLaw_finite : IsFiniteMeasure (P.residualLaw w) := by
  constructor
  rw [residualLaw,comap_subtypeVal_apply (P.compact_residual w).measurableSet,
    Set.image_univ,Subtype.range_coe]
  exact (P.compact_residual w).measure_lt_top

theorem sliceLaw_finite : IsFiniteMeasure (P.sliceLaw w) := by
  let : IsFiniteMeasure (P.residualLaw w) := P.residualLaw_finite w
  unfold sliceLaw
  infer_instance

def slicePoint (x : P.CompactFiber w) :=
  P.fiber x.1 w.star P.pivot P.origin (V,x.2.val)

def sliceWeight (x : P.CompactFiber w) :=
  (P.jacobi w.star P.pivot P.origin (V,x.2.val)).toNNReal

def slice (f : (Edge N M T → GroupQ) → ℝ≥0∞) :=
  ∫⁻ x, ↑(P.sliceWeight w V x) * f (P.slicePoint w V x) ∂P.sliceLaw w

variable {X : Type} [TopologicalSpace X] {B : X → Edge n m l → GroupQ}
  {x : X → P.CompactFiber w}

theorem weight_cont (a : Continuous B) (b : Continuous x) (c : ∀ i, Curvature (B i) w.parent) :
    Continuous (fun i => P.sliceWeight w (B i) (x i)) :=
  continuous_real_toNNReal.comp (P.jacobi_param w a (continuous_subtypeVal.comp b.snd) c
    (fun i => P.residual_subset w (x i).2.property))

theorem point_cont (a : Continuous B) (b : Continuous x) (c : ∀ i, Curvature (B i) w.parent) :
    Continuous (fun i => P.slicePoint w (B i) (x i)) :=
  P.fiber_param w a (continuous_subtypeVal.comp b.snd) c
    (fun i => P.residual_subset w (x i).2.property) b.fst

theorem slice_continuous {f : (Edge N M T → GroupQ) → ℝ≥0} (hf : Continuous f) :
    ContinuousOn (fun B => P.slice w B (fun U => ↑(f U))) (regular n m l w.parent) := by
  let : CompactSpace (P.residualBall w) := isCompact_iff_compactSpace.mp (P.compact_residual w)
  let : CompactSpace (regular n m l w.parent) :=
    isCompact_iff_compactSpace.mp (regular_closed w.parent).isCompact
  let : IsFiniteMeasure (P.sliceLaw w) := P.sliceLaw_finite w
  let r (z : regular n m l w.parent × P.CompactFiber w) := z.1.val
  have a : Continuous r := continuous_subtypeVal.comp continuous_fst
  have c (z) : Curvature (r z) w.parent := z.1.property
  have t := compact_test_continuous (P.sliceLaw w)
    ((P.weight_cont w a continuous_snd c).mul (hf.comp (P.point_cont w a continuous_snd c)))
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun V : regular n m l w.parent => P.slice w V.val (fun U => ↑(f U)))
  simpa only [Pi.mul_apply,Function.comp_def,ENNReal.coe_mul,slice,r] using t

end KSVacuum.Haar.Forest.Rect.Mesh

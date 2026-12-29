import KSVacuum.VarianceSymmetryParityIntegral

/-!
# Translation of regular conditional tests at every interior parent field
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
  {f : (Edge N M T → GroupQ) → ℝ≥0} (hf : Continuous f)
  (d : ∀ U, ¬ Curvature U w.child → f U = 0)
  (s : ∀ τ, P.time.axis.t τ = τ*k)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem layer_preimage (r : ℕ) :
    layerEquiv r ⁻¹' regular n m l δ = regular n m l δ := by
  ext W
  exact next_curvature W r

theorem layer_test (g ψ : (Edge n m l → GroupQ) → ℝ≥0∞) :
    (∫⁻ V in regular n m l δ, ψ V * g (nextLayer 1 V) ∂product probability (Edge n m l)) =
      ∫⁻ V in regular n m l δ, ψ ((layerEquiv 1).symm V) * g V
        ∂product probability (Edge n m l) := by
  symm
  rw [← (layer_law 1).setLIntegral_comp_preimage_emb (layerEquiv 1).measurableEmbedding,
    layer_preimage]
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

include s

omit [NeZero n] [NeZero m] in
theorem block_layer_test (g : (Edge N M T → GroupQ) → ℝ≥0∞)
    (ψ : (Edge n m l → GroupQ) → ℝ≥0∞) :
    (∫⁻ U, ψ ((layerEquiv 1).symm (P.block U)) * g U ∂product probability (Edge N M T)) =
      ∫⁻ U, ψ (P.block U) * g (nextLayer k U) ∂product probability (Edge N M T) := by
  rw [← (layer_law k).lintegral_comp_emb (layerEquiv k).measurableEmbedding]
  apply lintegral_congr
  intro U
  have e : P.block (layerEquiv k U) = layerEquiv 1 (P.block U) := P.block_next U s
  rw [e,MeasurableEquiv.symm_apply_apply]
  rfl

include hf d

theorem slice_next (b : Curvature V δ) (a : δ < w.parent) :
    P.slice w (nextLayer 1 V) (fun U => ↑(f U)) =
      P.slice w V (fun U => ↑(f (nextLayer k U))) := by
  let : IsOpenPosMeasure probability := by unfold probability; infer_instance
  let : IsOpenPosMeasure (product probability (Edge n m l)) :=
    Measure.pi.isOpenPosMeasure (fun _ : Edge n m l => probability)
  have u : ContinuousOn (fun V => P.slice w (nextLayer 1 V) (fun U => ↑(f U)))
      (regular n m l w.parent) :=
    (P.slice_continuous w hf).comp (layer_cont 1).continuousOn
      (fun W hW => (next_curvature W 1).mpr hW)
  have v := P.slice_continuous w (hf.comp (layer_cont k))
  refine continuous_tests_unique (μ := product probability (Edge n m l))
    (regular_closed _).measurableSet u v ?_ (regular_interior b a)
  intro ψ hψ p
  let g : (Edge N M T → GroupQ) → ℝ≥0∞ := fun U => ↑(f U)
  have m : Measurable g := (ENNReal.continuous_coe.comp hf).measurable
  have e (U) (h : ¬Curvature U w.child) : g U = 0 := by simp [g,d U h]
  have m' : Measurable (g ∘ nextLayer k) := m.comp (layer_cont k).measurable
  have e' (U) (h : ¬Curvature U w.child) : (g ∘ nextLayer k) U = 0 :=
    e _ (mt (next_curvature U k).mp h)
  refine (layer_test (δ := w.parent) (fun W => P.slice w W g) ψ).trans ?_
  refine (P.slice_test w m e (hψ.comp (layerEquiv 1).symm.measurable)
    (fun _ => p _)).symm.trans ?_
  exact (P.block_layer_test s g ψ).trans (P.slice_test w m' e' hψ p)

end KSVacuum.Haar.Forest.Rect.Mesh

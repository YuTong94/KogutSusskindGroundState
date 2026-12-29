import KSVacuum.CoverKernelReflectPositive
import KSVacuum.CoverKernelReflectCross

/-!
# Projection over normal links preserves positivity of the transfer
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M : ℕ} [NeZero N] [NeZero M] (K : Layer N M → Layer N M → ℝ)
  (c : Continuous (uncurry K))

def transfer (K : Layer N M → Layer N M → ℝ) (A B : Layer N M) :=
  ∫ g, K A (twist g B) ∂normalLaw N M

include c in
theorem transfer_continuous : Continuous (uncurry (transfer K)) := by
  have t : Continuous (uncurry (fun z : Layer N M × Layer N M =>
      fun g => K z.1 (twist g z.2))) :=
    c.comp (continuous_fst.fst.prodMk
      (twist_continuous.comp (continuous_snd.prodMk continuous_fst.snd)))
  have h := continuous_parametric_integral_of_continuous (μ := normalLaw N M) t isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

theorem frame_difference :
    MeasurePreserving (fun z : Frames N M × Frames N M => z.1⁻¹ * z.2)
      ((normalLaw N M).prod (normalLaw N M)) (normalLaw N M) :=
  measurePreserving_snd.comp (Haar.fiber (μ := normalLaw N M)
    (F := fun g h : Frames N M => g⁻¹ * h)
    (measurable_fst.inv.mul measurable_snd) (fun g => frames_left g⁻¹))

include c in
theorem transfer_double (e : ∀ A B g, K (twist g A) (twist g B) = K A B) :
    transfer K = bothSides (normalLaw N M) K (fun A g => twist g A) := by
  funext A B
  have h : Continuous (fun g => K A (twist g B)) :=
    c.comp (continuous_const.prodMk (twist_continuous.comp
      (continuous_id.prodMk continuous_const)))
  have p := frame_difference (N := N) (M := M)
  have q := integral_map (μ := (normalLaw N M).prod (normalLaw N M))
    p.measurable.aemeasurable h.aestronglyMeasurable
  rw [p.map_eq] at q
  refine q.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  change K A (twist (z.1⁻¹*z.2) B) = K (twist z.1 A) (twist z.2 B)
  rw [← e A _ z.1,← twist_mul,mul_inv_cancel_left]

theorem Gram.average_action {X Ω : Type} [MetricSpace Ω] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {L : Ω → Ω → ℝ} (p : Gram L) (s : ∀ x y, L x y = L y x)
    (w : Continuous (uncurry L)) (a : X → Ω → Ω) (e : Continuous (uncurry a)) :
    Gram (bothSides μ L (fun A g => a g A)) := by
  apply Gram.both μ p s w
  intro A
  exact e.comp (show Continuous (fun g : X => (g,A)) from continuous_id.prodMk continuous_const)

include c in
theorem transfer_gram (p : Gram K) (s : ∀ x y, K x y = K y x)
    (e : ∀ A B g, K (twist g A) (twist g B) = K A B) : Gram (transfer K) := by
  rw [transfer_double K c e]
  exact Gram.average_action (normalLaw N M) p s c (@twist N M) twist_continuous

theorem transfer_kernel (H : Crossing) (P : Axis → Crossing) :
    Kernel (transfer (bareStep (N := N) (M := M) H P)) where
  nonneg _ _ := integral_nonneg fun _ => (bare_kernel H P).nonneg _ _
  continuous := transfer_continuous _ (bare_kernel H P).continuous
  gram := transfer_gram (bareStep (N := N) (M := M) H P) (bare_kernel H P).continuous
    (bare_kernel H P).gram (bare_symm H P) (bare_twist H P)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

import KSVacuum.CoverKernelReflectIntegrate

/-!
# Exact doubled-time pushforward including every bounded Borel mark
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

theorem push_weight {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X → Y} (a : MeasurePreserving e μ ν)
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (m : Measurable g) (b : ∀ x, f x = g (e x)) :
    MeasurePreserving e (μ.withDensity f) (ν.withDensity g) := by
  refine ⟨a.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply a.measurable hs,withDensity_apply _ (a.measurable hs),
    withDensity_apply _ hs,← a.map_eq,setLIntegral_map hs m a.measurable]
  exact lintegral_congr b

open Quadrature.Hopf
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {K : Layer N M → Layer N M → ℝ} (c : Continuous (uncurry K))
  (p : ∀ A B, 0 ≤ K A B) (q : ∀ X Y g, K (twist g X) (twist g Y) = K X Y)

def merge (U : Edge N M (T*2) → GroupQ) : Edge N M T → GroupQ :=
  (shots N M T).symm (splitTrace (shots N M (T*2) U)).1

def boxMeasure (T : ℕ) [NeZero T] (K : Layer N M → Layer N M → ℝ) :=
  (product probability (Edge N M T)).withDensity (density K)

include c p q in
theorem merge_law :
    MeasurePreserving (@merge N M T) (boxMeasure (T*2) K) (boxMeasure T (fieldChain K K)) := by
  let : BorelSpace (Sequence N M T × Sequence N M T) := sequence_pair_borel
  have a : MeasurePreserving (splitTrace ∘ shots N M (T*2)) (boxMeasure (T*2) K)
      (((sequenceLaw N M T).prod (sequenceLaw N M T)).withDensity
        (fun z => ENNReal.ofReal (halves K z))) := by
    apply push_weight (splitTrace_law.comp shots_law) (halves_continuous c).measurable.ennreal_ofReal
    intro U
    rw [torus_density p,torus_shots,along_split q]
    rfl
  have e : ∀ A B, 0 ≤ fieldChain K K A B :=
    fun A B => integral_nonneg (fun _ => mul_nonneg (p _ _) (p _ _))
  have b : MeasurePreserving (shots N M T).symm
      ((sequenceLaw N M T).withDensity (fun x => ENNReal.ofReal (along (fieldChain K K) x)))
      (boxMeasure T (fieldChain K K)) := by
    apply push_weight (shots_law.symm (shots N M T)) (density_measurable
      (field_continuous c c).measurable)
    intro z
    rw [torus_density e,torus_shots,MeasurableEquiv.apply_symm_apply]
  exact b.comp ((skip_odd c p).comp a)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

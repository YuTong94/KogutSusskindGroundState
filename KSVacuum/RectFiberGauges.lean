import KSVacuum.RectFiberCombined

/-!
# Restoring the independent internal Haar variables on a restricted branch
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
open Set
variable (A : (Edge n m l → GroupQ) → P.Slot → GroupQ)
  {S : Set (Edge n m l → GroupQ)}
open Atlas.ArrayChart
open scoped ENNReal
variable {D : Set ((Edge n m l → GroupQ) × (P.Residual → GroupQ))}
variable {F : ((P.Slot → GroupQ) × (P.Residual → GroupQ)) → ℝ≥0∞}
variable {d : ℝ} (Z : (Edge n m l → GroupQ) → P.Residual → GroupQ)
  {T₀ : Set ((Edge n m l → GroupQ) × (P.Residual → Color))}
variable {φ : (Edge N M T → GroupQ) → ℝ≥0∞}

theorem separated_borel (D : Type) [TopologicalSpace D] [T2Space D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D] :
    MeasurableSpace.CountablySeparated D := by infer_instance

theorem countable_triple (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :
    MeasurableSpace.CountablySeparated ((I → GroupQ) × (J → GroupQ) × (K → GroupQ)) := separated_borel _

theorem measurable_restore : Measurable (P.separate (G := GroupQ)).symm := by
  have := countable_triple P.Internal P.Slot P.Residual
  have e := (P.separate_haar probability).measurable.measurableEmbedding P.separate.injective
  apply e.measurable_comp_iff.mp
  rw [Equiv.self_comp_symm]
  exact measurable_id

def release (S : Set ((P.Slot → GroupQ) × (P.Residual → GroupQ))) :=
  (P.separate (G := GroupQ)) ⁻¹' (univ ×ˢ S)

theorem release_integral {S : Set ((P.Slot → GroupQ) × (P.Residual → GroupQ))}
    (hs : MeasurableSet S) (f : Measurable φ) :
    (∫⁻ U in P.release S, φ U ∂product probability (Edge N M T)) =
      ∫⁻ H, ∫⁻ v in S, φ (P.separate.symm (H,v)) ∂P.jointLaw ∂product probability P.Internal := by
  have l := (P.separate_haar probability).restrict_preimage (MeasurableSet.univ.prod hs)
  have b := f.comp P.measurable_restore
  have t := lintegral_map b l.measurable
    (μ := (product probability (Edge N M T)).restrict (P.release S))
  unfold release at t ⊢
  rw [l.map_eq,setLIntegral_prod _ b.aemeasurable,Measure.restrict_univ] at t
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at t
  exact t.symm

end KSVacuum.Haar.Forest.Rect.Mesh

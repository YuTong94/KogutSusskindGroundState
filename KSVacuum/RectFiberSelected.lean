import KSVacuum.RectFiberContinuous

/-!
# The image of an arbitrary regular parent branch is measurable and injective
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

def inverseBranch (B : Edge n m l → GroupQ) := P.restored B (A B) R L

theorem inverse_cont (a : ContinuousOn A S) (h : ∀ B ∈ S, P.Nearby B (A B) R L) :
    ContinuousOn (P.inverseBranch R L A) S := by
  intro B e
  have v : ContinuousWithinAt (fun C => (C,A C,R)) S B :=
    continuousWithinAt_id.prodMk ((a B e).prodMk continuousWithinAt_const)
  exact (P.restored_cont _ _ _ _ (h B e)).comp_continuousWithinAt
    (f := fun C => (C,A C,R)) v

theorem inverse_branch_inj (h : ∀ B ∈ S, P.Nearby B (A B) R L) :
    InjOn (P.inverseBranch R L A) S := by
  intro B e C t q
  apply P.orient.injective
  rw [← P.output_restored B (A B) R (fun _ => 1) L (h B e),
      ← P.output_restored C (A C) R (fun _ => 1) L (h C t)]
  exact congrArg (P.output R (fun _ => 1)) q

theorem inverse_image (h : ∀ B ∈ S, P.Nearby B (A B) R L) :
    P.output R H '' (P.inverseBranch R L A '' S) = P.orient '' S := by
  rw [image_image]
  exact image_congr fun B e => P.output_restored B (A B) R H L (h B e)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem orient_integral (hs : MeasurableSet S) (F : (P.Slot → GroupQ) → ENNReal) :
    (∫⁻ v in P.orient '' S, F v ∂product probability P.Slot) =
      ∫⁻ B in S, F (P.orient B) ∂product probability (Edge n m l) := by
  have e := P.orient_law.measurable.measurableEmbedding P.orient.injective
  have a := P.orient_law.restrict_preimage (e.measurableSet_image.mpr hs)
  rw [Set.preimage_image_eq _ P.orient.injective] at a
  rw [← a.map_eq,e.lintegral_map]

end KSVacuum.Haar.Forest.Rect.Mesh

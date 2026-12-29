import KSVacuum.RectFiberParents

/-!
# The color-major and link-major tangent spaces use the same conjugating permutation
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

def arrange : (P.Star → Angles) ≃ₗ[ℝ] (P.Slot → Color) where
  toFun Y a i := Y a.1 i (ports.symm a.2)
  invFun Z s i j := Z (s,ports j) i
  left_inv Y := by funext s i j; simp
  right_inv Z := by funext a i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def permute : (P.Star → Angles) ≃L[ℝ] (P.Slot → Color) :=
  P.arrange.toContinuousLinearEquiv

omit [NeZero N] [NeZero M] [NeZero T] in
theorem permute_put : put X (P.permute Y) = P.perturbed X Y := rfl

theorem relative_eq (e : P.block (P.assemble X Y R H) = B) :
    relative (P.perturbed X Y) (P.output R H) =
      P.permute ∘ P.variation B X Y R H ∘ P.permute.symm := by
  funext Z a i
  obtain ⟨s,p⟩ := a
  obtain ⟨j,rfl⟩ := ports.surjective p
  have p : put (P.perturbed X Y) Z = P.perturbed (P.perturbed X Y) (P.permute.symm Z) := by
    rw [← P.permute_put (P.perturbed X Y) (P.permute.symm Z),ContinuousLinearEquiv.apply_symm_apply]
  have w (V : P.Star → Angles) : P.permute V (s,ports j) i = V s i j := by
    change V s i (ports.symm (ports j)) = _
    rw [Equiv.symm_apply_apply]
  simp only [Function.comp_apply,w]
  rw [relative,p,output_assemble,output_assemble,e,ArrayChart.read,orient_target,orient_target]
  rfl

end KSVacuum.Haar.Forest.Rect.Mesh

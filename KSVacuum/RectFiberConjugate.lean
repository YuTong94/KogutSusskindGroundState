import KSVacuum.RectFiberLayout

/-!
# The Haar Jacobian is unchanged by reordering tangent coordinates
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

theorem conjugate_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {f : E → E}
    (h : DifferentiableAt ℝ f 0) :
    DifferentiableAt ℝ (e ∘ f ∘ e.symm) 0 ∧
    (fderiv ℝ (e ∘ f ∘ e.symm) 0).det = (fderiv ℝ f 0).det := by
  have d : HasFDerivAt f (fderiv ℝ f 0) (e.symm 0) := by
    rw [map_zero]; exact h.hasFDerivAt
  have u := e.hasFDerivAt.comp (f := f ∘ e.symm) 0 (d.comp 0 e.symm.hasFDerivAt)
  refine ⟨u.differentiableAt,?_⟩
  rw [u.fderiv]
  exact LinearMap.det_conj (fderiv ℝ f 0).toLinearMap e.toLinearEquiv

theorem haar_derivative (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius)
    (e : P.block (P.assemble X Y R H) = B) :
    DifferentiableAt ℝ (relative (P.perturbed X Y) (P.output R H)) 0 ∧
    ArrayChart.jacobian (P.output R H) (P.perturbed X Y) =
      (fderiv ℝ (P.variation B X Y R H) 0).det := by
  rw [ArrayChart.jacobian,P.relative_eq B X Y R H e]
  obtain ⟨a,c⟩ := conjugate_deriv P.permute
    (P.variation_deriv B X Y R H L h b).differentiableAt
  exact ⟨a,by rw [c,abs_of_pos (P.variation_pos B X Y R H L h b)]⟩

end KSVacuum.Haar.Forest.Rect.Mesh

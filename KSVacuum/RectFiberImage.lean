import KSVacuum.RectFiberConjugate

/-!
# The output lies inside its logarithm chart whenever the star means are regular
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

theorem inside_output (a : Good (P.coefficients B X R s) (Y s)) :
    gap (P.target s j (P.block (P.assemble X Y R H)) * (P.target s j B)⁻¹) <
      Chart.width / 4 := by
  rw [assemble_output]
  change ‖reprQ (normalize _ _) - 1‖ < _
  rw [normalize_repr,ite_eq_right (norm_ne_zero_iff.mpr (a.ne j))]
  exact a.chart j

theorem output_chart (a : ∀ s, Good (P.coefficients B X R s) (Y s)) :
    put (P.orient B) (ArrayChart.read (P.orient B) (P.output R H (P.perturbed X Y))) =
      P.output R H (P.perturbed X Y) := by
  funext w
  obtain ⟨s,p⟩ := w
  obtain ⟨j,rfl⟩ := ports.surjective p
  rw [put,ArrayChart.read,output_assemble,orient_target,orient_target,
      rotate_angle (P.inside_output s j B X Y R H (a s)),inv_mul_cancel_right]

theorem output_in_chart (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    ∀ᶠ V : P.Slot → Color in 𝓝 0, put (P.orient B)
      (ArrayChart.read (P.orient B) (P.output R H (put (P.perturbed X Y) V))) =
      P.output R H (put (P.perturbed X Y) V) := by
  have w (s : P.Star) : ∀ᶠ Z : P.Star → Angles in 𝓝 0,
      Good (P.coefficients B (P.perturbed X Y) R s) (Z s) := by
    simp only [shift_coefficients]
    exact ((continuous_apply s).tendsto 0).eventually (L.moving _ _ (h s) (b s))
  have e : Tendsto P.permute.symm (𝓝 0) (𝓝 0) := by
    simpa using P.permute.symm.continuous.tendsto 0
  filter_upwards [e.eventually (eventually_all.mpr w)] with V g
  have r := P.output_chart B _ (P.permute.symm V) R H g
  rwa [← P.permute_put _ (P.permute.symm V),ContinuousLinearEquiv.apply_symm_apply] at r

end KSVacuum.Haar.Forest.Rect.Mesh

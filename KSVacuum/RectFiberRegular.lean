import KSVacuum.RectFiberImage
import KSVacuum.ArrayChartRegular

/-!
# Regularity and the inverse Jacobian on the reconstructed branch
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

def restored := P.perturbed X (P.solves B X R L)

def reservedDensity := P.reservedWeight B X (P.solves B X R L) R

theorem output_restored (h : P.Nearby B X R L) :
    P.output R H (P.restored B X R L) = P.orient B :=
  P.output_reconstruct B X R H L h

theorem restored_regular (h : P.Nearby B X R L) :
    ArrayChart.Regular (P.output R H) (P.restored B X R L) ∧
    0 < ArrayChart.jacobian (P.output R H) (P.restored B X R L) ∧
    (ArrayChart.jacobian (P.output R H) (P.restored B X R L))⁻¹ =
      P.reservedDensity B X R L := by
  let Y := P.solves B X R L
  have b : ∀ s, ‖Y s‖ ≤ L.radius := fun s =>
    (P.solved_bound s B X R L h).le.trans (half_le_self L.positive.le)
  have e : P.block (P.assemble X Y R H) = B := P.block_reconstruct B X R H L h
  obtain ⟨a,c⟩ := P.haar_derivative B X Y R H L h b e
  have d := P.variation_pos B X Y R H L h b
  refine ⟨regular_of_chart _ _ a ?_,c.symm ▸ d,?_⟩
  · rw [output_restored _ _ _ _ _ _ h]
    exact P.output_in_chart B X Y R H L h b
  change (ArrayChart.jacobian _ (P.perturbed X Y))⁻¹ = P.reservedWeight B X Y R
  rw [c,← abs_of_pos d]
  exact P.reserved_volume B X Y R H L h b

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.VarianceSymmetryHistoryStep
import KSVacuum.ScaleLoss

/-!
# An extensive one-step band charge in parent volume units for uneven meshes
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β : ℝ} {U V : GridLevel X Y c B β}
  (h : GridMove U V)

/-- The code of a scalar in its parent cell gives a bound even on a mesh
containing wider cells along one or both spatial directions. -/
theorem GridMove.band_count :
    (Fintype.card h.P.Scalar : ℝ) ≤ (multiplicity h.k:ℝ) * V.sites := by
  have s := Fintype.card_le_of_injective _ h.P.location_injective
  conv_rhs at s => rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
  unfold GridLevel.sites
  exact_mod_cast s

theorem GridMove.band_charge (K d z : ℝ) :
    K * (Fintype.card h.P.Scalar : ℝ) * (z^4 + Scales.tail d z) ≤
      (|K| * (multiplicity h.k:ℝ)) * V.sites * (z^4 + Scales.tail d z) := by
  have a : 0 ≤ Scales.tail d z := (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (by positivity) a)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self K) h.band_count (Nat.cast_nonneg _) (abs_nonneg _)

end KSVacuum.Haar.Forest.Rect.Mesh

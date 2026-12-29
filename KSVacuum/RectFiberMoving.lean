import KSVacuum.RectFiberBranch

/-!
# Output deviations in the moving reserved-link frames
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

theorem shift_coefficients :
    P.coefficients B (P.perturbed X Y) R s = recenter (P.coefficients B X R s) (Y s) := by
  funext j z
  rw [coefficients,perturbed,Equiv.symm_apply_apply,recenter,contribution,coefficients]
  simp only [map_mul,mul_assoc]
  rw [show ∀ a, reprQ (rotate a) = exp (embed a) from rotate_val]

def discrepancy (s : P.Star) : Angles := fun i j =>
  angle (P.target s j (P.block (P.assemble X Y R H)) * (P.target s j B)⁻¹) i

theorem discrepancy_eq (g : Good (P.coefficients B X R s) (Y s)) :
    P.discrepancy B X Y R H s = equation (P.coefficients B X R s) (Y s) := by
  funext i j
  exact congrFun (P.assemble_angle s j B X Y R H g) i

def variation (Z : P.Star → Angles) :=
  P.discrepancy B (P.perturbed X Y) Z R H

theorem moving_system (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    P.variation B X Y R H =ᶠ[𝓝 0] fun Z s =>
      equation (recenter (P.coefficients B X R s) (Y s)) (Z s) := by
  have w (s : P.Star) : ∀ᶠ Z : P.Star → Angles in 𝓝 0,
      Good (P.coefficients B (P.perturbed X Y) R s) (Z s) := by
    simp only [shift_coefficients]
    exact ((continuous_apply s).tendsto 0).eventually (L.moving _ _ (h s) (b s))
  filter_upwards [eventually_all.mpr w] with Z hz
  funext s
  exact (P.discrepancy_eq s B _ Z R H (hz s)).trans (by rw [shift_coefficients])

end KSVacuum.Haar.Forest.Rect.Mesh

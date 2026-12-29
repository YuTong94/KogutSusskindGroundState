import KSVacuum.RectFiberPositive
import KSVacuum.ExponentialDensityNormalized

/-!
# The explicit normalized density in the rectangular change of variables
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

open Real

def freeFactor (y : Color) :=
  1/(16*π^2) * Real.sinc (√(y 0^2+y 1^2+y 2^2)/2)^2

def jacobi (z : (Edge n m l → GroupQ) × (P.Residual → Color)) :=
  P.detWeight L A (expand Z z) * ∏ r, freeFactor (z.2 r)

theorem density_formula (u : LinkBox d)
    (z : (Edge n m l → GroupQ) × (P.Residual → Color)) :
    P.volumeFactor L A Z d z = P.jacobi L A Z z := by
  unfold volumeFactor ArrayChart.jac jacobi freeFactor
  simp_rw [ExponentialDensity.formula _ u]
  rw [mul_comm]

theorem jacobi_pos (u : LinkBox d) (h : P.Admissible L A Z d T₀)
    {z : (Edge n m l → GroupQ) × (P.Residual → Color)} (e : z ∈ T₀) :
    0 < P.jacobi L A Z z := by
  rw [← P.density_formula L A Z u]
  exact (P.volume_positive L A Z u h e).1

theorem full_integral (u : LinkBox d) (a : Continuous A) (hm : Measurable Z)
    (q : MeasurableSet T₀) (h : P.Admissible L A Z d T₀) (f : Measurable φ) :
    (∫⁻ U in P.branch L A Z T₀, φ U ∂product probability (Edge N M T)) =
      ∫⁻ H, ∫⁻ B, ∫⁻ y in along T₀ B, ENNReal.ofReal (P.jacobi L A Z (B,y)) *
        φ (P.fiber H L A Z (B,y)) ∂volume ∂product probability (Edge n m l)
          ∂product probability P.Internal := by
  rw [P.fiber_integral L A Z u a hm q h f]
  apply lintegral_congr
  intro H
  apply lintegral_congr
  intro B
  apply setLIntegral_congr_fun (along_meas q B)
  intro y hy
  have m := (P.volume_positive L A Z u h (z := (B,y)) hy).2
  simp only [m,P.density_formula L A Z u]

end KSVacuum.Haar.Forest.Rect.Mesh

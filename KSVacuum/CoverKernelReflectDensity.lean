import KSVacuum.CoverKernelReflectLayout
import KSVacuum.RegularUpperPressureBox
import KSVacuum.MicroHeatConvolution

/-!
# Product Haar integral of an actual transfer density
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

open Quadrature.Hopf
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {K : Layer N M → Layer N M → ℝ} (c : Continuous (uncurry K)) (p : ∀ A B, 0 ≤ K A B)

def torus (K : Layer N M → Layer N M → ℝ) (U : Edge N M T → GroupQ) :=
  ∏ t, K (plane U t) (back U t)

def torusMass (K : Layer N M → Layer N M → ℝ) (T : ℕ) [NeZero T] :=
  ∫ U, torus K U ∂product probability (Edge N M T)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem pair_continuous (t : ZMod T) : Continuous
    (fun U : Edge N M T → GroupQ => (plane U t,back U t)) := by
  unfold plane back
  fun_prop

omit [NeZero N] [NeZero M] in
include c in
theorem torus_continuous : Continuous (torus (T := T) K) := by
  unfold torus
  exact continuous_finsetProd _ fun t _ => c.comp (pair_continuous t)

omit [NeZero N] [NeZero M] in
include p in
theorem torus_nonneg (U : Edge N M T → GroupQ) : 0 ≤ torus K U :=
  prod_nonneg fun _ _ => p _ _

omit [NeZero N] [NeZero M] in
include p in
theorem torus_density (U : Edge N M T → GroupQ) :
    density K U = ENNReal.ofReal (torus K U) :=
  (ENNReal.ofReal_prod_of_nonneg (fun _ _ => p _ _)).symm

include c p in
theorem torus_mass :
    (∫⁻ U, density K U ∂product probability (Edge N M T)).toReal = torusMass K T := by
  rw [torusMass,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (torus_nonneg p))
    (torus_continuous c).aestronglyMeasurable]
  simp_rw [torus_density p]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

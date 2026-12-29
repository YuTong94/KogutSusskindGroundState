import KSVacuum.CoverKernelReflectDensity
import KSVacuum.CoverKernelReflectProjection

/-!
# Exact cyclic representation of a projected transfer mass
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

open Quadrature.Hopf
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {K : Layer N M → Layer N M → ℝ} (c : Continuous (uncurry K))

omit [NeZero N] [NeZero M] in
theorem torus_layers (K : Layer N M → Layer N M → ℝ) (A : ZMod T → Layer N M)
    (g : ZMod T → Frames N M) :
    torus K ((layers N M T).symm (A,g)) =
      ∏ t, K (A t) (twist (g t) (A (t+1))) := by
  simp only [torus,back_twist,layers_normal,layers_plane]

include c in
theorem mass_cycle :
    torusMass K T = cycle (planeLaw N M) T (fun _ => transfer K) := by
  have e := (layers_law (N := N) (M := M) (T := T)).symm (layers N M T)
  have q := (e.integrable_comp (torus_continuous c).aestronglyMeasurable).mpr
    (int_compact (torus_continuous c))
  unfold Function.comp at q
  rw [torusMass,← e.integral_comp',integral_prod _ q]
  apply integral_congr_ae
  filter_upwards with A
  simp only [torus_layers,word]
  exact integral_fintype_prod_eq_prod (E := fun _ : ZMod T => Frames N M)
    (fun t g => K (A t) (twist g (A (t+1))))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

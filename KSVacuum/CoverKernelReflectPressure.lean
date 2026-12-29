import KSVacuum.CoverKernelReflectSpatial

/-!
# Unmarked masses in rotated coordinates at every split
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : a*s ≤ 1)

include ha hs h in
theorem magnetic_partition (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    Z₀ N M T a s = torusMass (magneticStep a s (@spatialPotential N M _ _)) T :=
  torus_mass (magnetic_continuous ha hs spatialPotential_continuous)
    (fun A B => (magnetic_range ha hs (fun Z => (spatialPotential_range Z).1) h A B).1)

theorem east_partition (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    Z₀ N M T a s = torusMass (eastKernel (M := M) (T := T) ha hs h) N := by
  rw [magnetic_partition ha hs h]
  simpa only [markedMass,Function.comp_apply,one_mul,torusMass] using
    east_marked ha hs h (fun _ : Edge M T N → GroupQ => 1)

theorem north_partition (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    Z₀ N M T a s = torusMass (northKernel (T := T) (N := N) ha hs h) M := by
  rw [magnetic_partition ha hs h]
  simpa only [markedMass,Function.comp_apply,one_mul,torusMass] using
    north_marked ha hs h (fun _ : Edge T N M → GroupQ => 1)

variable (small : 36*(a*s) ≤ 1)
include ha hs small

theorem east_unmarked (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    Tendsto (fun n => torusMass (eastKernel (M := M) (T := T*2^n)
      ha (by positivity) (split_bound ha hs small n)) N) atTop (𝓝 (Z N M T a s)) :=
  (Z_limit ha hs small N M T).congr fun n =>
    east_partition ha (by positivity) (split_bound ha hs small n) N M (T*2^n)

theorem north_unmarked (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    Tendsto (fun n => torusMass (northKernel (N := N) (T := T*2^n)
      ha (by positivity) (split_bound ha hs small n)) M) atTop (𝓝 (Z N M T a s)) :=
  (Z_limit ha hs small N M T).congr fun n =>
    north_partition ha (by positivity) (split_bound ha hs small n) N M (T*2^n)

theorem sampled_partition (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    Z N M T a s = torusMass (kernelLimit a s (@spatialPotential N M _ _)) T :=
  torus_mass (spatial_continuous ha hs small) (fun A B => (spatial_positive ha hs small A B).le)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

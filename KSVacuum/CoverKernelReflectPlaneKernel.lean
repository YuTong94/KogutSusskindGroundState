import KSVacuum.CoverKernelReflectSampledGram
import KSVacuum.CoverKernelReflectProjection
import KSVacuum.RegularUpperHolderBorel

/-!
# Positive plane kernels for both split and continuous transfers
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M : ℕ} [NeZero N] [NeZero M]

structure PlaneKernel (K : Layer N M → Layer N M → ℝ) : Prop where
  kernel : Kernel K
  flip : ∀ x y, K x y = K y x
  invariant : ∀ X Y g, K (twist g X) (twist g Y) = K X Y

theorem bare_plane (H : Crossing) (P : Axis → Crossing) :
    PlaneKernel (bareStep (N := N) (M := M) H P) :=
  ⟨bare_kernel H P,bare_symm H P,bare_twist H P⟩

theorem sampled_plane {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1) :
    PlaneKernel (kernelLimit a s (@spatialPotential N M _ _)) :=
  ⟨sampled_kernel ha hs h,limit_symm _ _ _,sampled_twist ha hs h⟩

variable {K : Layer N M → Layer N M → ℝ}

theorem PlaneKernel.transfer (h : PlaneKernel K) : Kernel (MicroSlice.transfer K) where
  nonneg _ _ := integral_nonneg fun _ => h.kernel.nonneg _ _
  continuous := transfer_continuous K h.kernel.continuous
  gram := transfer_gram K h.kernel.continuous h.kernel.gram h.flip h.invariant

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

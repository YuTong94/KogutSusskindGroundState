import KSVacuum.CoverKernelReflectFiner
import KSVacuum.CoverKernelReflectObservables

/-!
# Limit of marked spatial transfers along either refined transverse mesh
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {N M T J : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero J]
  {W : ZMod J → ℕ} {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1)

theorem east_limit (D : Cut N J W) (F : ∀ i, Strip M T (W i) → ℝ)
    (b : ∀ i, BoundedMark (F i)) :
    Tendsto (fun n : ℕ => markedMass (eastKernel ha (by positivity) (split_bound ha hs h n))
      (D.test (fun i => F i ∘ (eastAcross M (T*2^n) T (2^n)).read))) atTop
      (𝓝 (markedMass (kernelLimit a s spatialPotential) (D.test F ∘ eastView))) := by
  refine (split_limit ha hs h ((D.test_bounded F b).comp east_measurable)).congr fun n => ?_
  rw [← east_marked]
  apply congrArg (markedMass _)
  funext U
  exact (east_matches (T := T) (2^n) U).test D F

theorem north_limit (D : Cut M J W) (F : ∀ i, Strip T N (W i) → ℝ)
    (b : ∀ i, BoundedMark (F i)) :
    Tendsto (fun n : ℕ => markedMass (northKernel ha (by positivity) (split_bound ha hs h n))
      (D.test (fun i => F i ∘ (northAcross N (T*2^n) T (2^n)).read))) atTop
      (𝓝 (markedMass (kernelLimit a s spatialPotential) (D.test F ∘ northView))) := by
  refine (split_limit ha hs h ((D.test_bounded F b).comp north_measurable)).congr fun n => ?_
  rw [← north_marked]
  apply congrArg (markedMass _)
  funext U
  exact (north_matches (T := T) (2^n) U).test D F

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

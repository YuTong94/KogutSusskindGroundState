import KSVacuum.CoverKernelReflectPhysical

/-!
# Finite convolution preserves simultaneous vertex gauge invariance
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M : ℕ} [NeZero N] [NeZero M]
  {K : Layer N M → Layer N M → ℝ}

theorem chain_twist (c : Continuous (uncurry K))
    (q : ∀ X Y g, K (twist g X) (twist g Y) = K X Y)
    (A B : Layer N M) (g : Frames N M) :
    fieldChain K K (twist g A) (twist g B) = fieldChain K K A B := by
  have v : Continuous (fun Z => K (twist g A) Z * K Z (twist g B)) :=
    (field_left c _).mul (field_right c _)
  have b := twist_law g
  have e := integral_map (μ := planeLaw N M) b.measurable.aemeasurable v.aestronglyMeasurable
  rw [b.map_eq] at e
  refine e.trans ?_
  apply integral_congr_ae
  filter_upwards with Z
  rw [q,q]

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : a*s ≤ 1)
include ha hs h

theorem dyadic_twist (n : ℕ) (A B : Layer N M) (g : Frames N M) :
    dyadicKernel a spatialPotential n s (twist g A) (twist g B) =
      dyadicKernel a spatialPotential n s A B := by
  induction n generalizing s A B g with
  | zero => rw [dyadic_zero,← physical_bare ha hs h,bare_twist]
  | succ n ih =>
    rw [dyadic_succ]
    exact chain_twist (dyadic_continuous ha (half_pos hs) spatialPotential_continuous n)
      (ih (half_pos hs) (by linarith only [h])) A B g

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

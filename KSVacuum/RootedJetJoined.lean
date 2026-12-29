import KSVacuum.RootedJetIntermediate

/-!
# The exponentially small re-centering error at an intermediate scale
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow hiding tip
variable {n m l R d : ℕ} [NeZero n] [NeZero m] [NeZero l]
  (v : Energy.Lattice) (A : Edge n m l → ℍ) (x : Vert n m l) (e : Edge n m l)
  (i j : Fin 3) (a : Index) (s : Linearized.Skew A) (fit : FitsWindow n m l R)
variable {N M T k : ℕ} (w : Energy.Lattice) (b : Series.Slot)
  (L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ))
variable [NeZero N] [NeZero M] [NeZero T]
  {φ : Vert N M T → Vert n m l} {μ β E D : ℝ} (p : 0 < μ) (q : μ ≤ β/2/2/2)
  (z : ‖A‖ ≤ D) (g : CurlBound k β E φ L) (h : PreservesGradients L)
  (c : φ (project N M T w) = project n m l v)

include s fit p q z g h c

theorem joined_error :
    |readSlot N M T w b (L (colourField A)) -
        ∑' a, boxMatrix L R v w b a * readSlot n m l v a A| ≤
      truncationPrice μ D * exp (-(μ/2)*R) * (exp (μ*slotDistance w b/k) *
        (Local.amplitude (rowBase E μ) k * (1+(slotDistance w b:ℝ))^2)) := by
  have y := reconstruction_error v A s fit p z
  have u : Growing (φ (project N M T w)) (8*μ)
      (truncationPrice μ D * exp (-(μ/2)*R) * exp μ)
      (centredField (project n m l v) A - reconstructed v R A) := by rw [c]; exact y
  have e := g.reading p.le q (mul_nonneg (truncation_nonneg p ((norm_nonneg _).trans z))
    (exp_pos _).le) w b u
  rw [← centre_invariant A (project n m l v) w b L h,← intermediate_sum,
    ← map_sub,← map_sub]
  exact e

end KSVacuum.Haar.Forest.Rect.Mesh

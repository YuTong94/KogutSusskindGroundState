import KSVacuum.VarianceSymmetryInterpolate
import KSVacuum.VarianceSymmetryCopy

/-!
# Derivative comparison from scalar repetition and the exterior estimate
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l N M T L J R : ℕ} (v : Energy.Lattice)

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

namespace ParentTiling
variable (h : ParentTiling n m l N M T)
    {F : Energy.Lattice → (Edge n m l → Color) → ℝ}
    {G : Energy.Lattice → (Edge N M T → Color) → ℝ}
    {ρ μ ν C A : ℝ} {K : ℕ → ℝ}
    (f : Influence (project n m l v) ρ μ C K (F v))
    (g : Influence (project N M T v) ρ μ C K (G v)) (p : 0 < ν)
    (s : ∀ X, ‖X‖ ≤ ρ → |F v X - G v (h.angles X)| ≤ A * exp (-ν * R))

include g s in
theorem local_error (X : Edge n m l → Color) (hx : ‖X‖ ≤ ρ) :
    ‖F v X - G v (h.localAngles v R X)‖ ≤ (|A| + C) * exp (-(min μ ν * R)) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G v (h.angles X)) _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [Real.norm_eq_abs]
    refine (s X hx).trans (mul_le_mul (le_abs_self A) (Real.exp_le_exp.mpr ?_) (exp_pos _).le (abs_nonneg _))
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
  refine (g.outside R _ (map_inside h.angles h.angles_norm hx)).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)))) g.size

include f g p s in
theorem lifted_entry (fit : FitsWindow n m l R) (small : R ≤ L) (large : R ≤ J)
    {d : ℕ} (q : Slots d) (a : reach v q ≤ R) :
    |jetTensor (treePick n m l L) F d v q - jetTensor (treePick N M T J) G d v q| ≤
      tailPrice (|A| + C) ρ K d * exp (-(min μ ν * R / 2^d)) := by
  let X := fun i => insertColour (treePick n m l L v (q i).1) (axis (q i).2)
  have t : ∀ i, ‖X i‖ ≤ 1 := fun i => (insert_bound ..).trans (axis_norm _)
  have y := mixed_entry (h.localAngles v R) (h.localAngles_norm v R) f.radius
    (mul_nonneg (lt_min f.rate p).le (Nat.cast_nonneg R)) (add_nonneg (abs_nonneg A) g.size)
    f.smooth g.smooth (h.local_error v g s) f.bound g.bound d X t
  have b : (fun i => h.localAngles v R (X i)) =
      fun i => insertColour (treePick N M T J v (q i).1) (axis (q i).2) := by
    funext i
    have u : Series.distance v (q i).1 ≤ reach v q :=
      Finset.le_sup (f := fun i => Series.distance v (q i).1) (mem_univ i)
    exact h.local_pick v fit (q i).1 (u.trans a) (axis (q i).2) small large
  rw [b] at y
  rw [jetTensor,jetTensor,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg d.factorial : (0:ℝ) ≤ _)]
  refine (div_le_self (abs_nonneg _) ?_).trans y
  exact_mod_cast Nat.factorial_pos d

end ParentTiling

end KSVacuum.Haar.Forest.Rect.Mesh

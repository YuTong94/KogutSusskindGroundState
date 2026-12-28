import KSVacuum.SegmentQuadratic

/-!
# Lower bounds and exponential decay for the radially averaged Hessian
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
open Metric intervalIntegral
variable {A : ℝ → Mat I} {R : ℝ} {x y : I → ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {t : ℝ}

def weighted (Q : (I → ℝ) → Mat I) (x : I → ℝ) (t : ℝ) :=
  weight t • Q (t • x)

def radial (Q : (I → ℝ) → Mat I) (x : I → ℝ) := integral (weighted Q x)

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem along (hx : x ∈ closedBall 0 R) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t • x ∈ closedBall 0 R :=
  (convex_closedBall (0 : I → ℝ) R).smul_mem_of_zero_mem (mem_closedBall_self h.radius) hx ht

theorem entry (i j : I) : ContinuousOn (fun y => Q y i j) (closedBall 0 R) := by
  have a : LipschitzOnWith (⟨L,h.constant⟩ : NNReal) (fun y => Q y i j) (closedBall 0 R) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro y hy z hz
    rw [Real.dist_eq,dist_eq_norm_sub]
    have l := (h.lipschitz y hy z hz).row i
    exact (single_le_sum (f:=fun k => |(Q y-Q z) i k|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans l
  exact a.continuousOn

theorem regular (hx : x ∈ closedBall 0 R) : Regular (weighted Q x) := by
  intro i j
  have p : ContinuousOn (fun t : ℝ => Q (t • x) i j) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (h.entry i j).comp (f:=fun t : ℝ => t • x)
      (by fun_prop) (fun _ ht => h.along hx ht)
  exact (show Continuous (fun t : ℝ => weight t) by unfold weight; fun_prop).continuousOn.mul p

theorem local_radial (hx : x ∈ closedBall 0 R) :
    Localized G α c (2*M) (radial Q x) := by
  have m := h.center.size
  refine ⟨h.center.exponent,h.center.gap,by positivity,
    integral_bound (h.regular hx) ?_,averaged_lower (h.regular hx) ?_⟩
  · intro t ht
    exact ((h.control _ (h.along hx ht)).localize.smul (weight_range ht).1).mono
      (mul_le_mul_of_nonneg_right (weight_range ht).2 m)
  intro t ht y
  change weight t*c * _ ≤ form (weighted Q x t) y
  rw [weighted,form_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.control _ (h.along hx ht)).positive y) (weight_range ht).1

theorem sym_radial (hx : x ∈ closedBall 0 R) : (radial Q x).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [conjTranspose_apply,star_trivial,radial,integral,Matrix.of_apply,Matrix.of_apply]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have u := (h.symmetry _ (h.along hx ht)).smul (show IsSelfAdjoint (weight t) from star_trivial _)
  have e := congrArg (fun P : Mat I => P i j) u.eq
  simpa only [conjTranspose_apply,star_trivial,weighted] using e

end Family
end KSVacuum.Hessian

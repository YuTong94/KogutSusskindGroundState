import KSVacuum.MicroQuadraticSiteCost

/-!
# Pointwise and Lipschitz bounds for the site action on a fixed ball of paths
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace Locality
open Perturbed.Variance.Roots

abbrev PairPath (N M : ℕ) := RealPath N M × RealPath N M

def localFunctional (c : ℝ) (x : SpatialSite N M) (u : PairPath N M) :=
  siteAction c u.1 u.2 x

variable {u v : PairPath N M} {A : ℝ}

theorem functional_cost (c : ℝ) (x : SpatialSite N M) (b : ‖u‖ ≤ A) :
    Costed (actionPrice c (fun _ => max A 1)) u (localFunctional c x) := by
  have h := Costed.ident b
  exact action_cost (h.post _ fst_cost) (h.post _ snd_cost) c x

def siteConstant (c A : ℝ) :=
  |actionPrice c (fun _ => max A 1) 0| + |actionPrice c (fun _ => max A 1) 1|

theorem siteConstant_nonneg (c A : ℝ) : 0 ≤ siteConstant c A := by
  unfold siteConstant
  positivity

theorem functional_bound (c : ℝ) (x : SpatialSite N M) (b : ‖u‖ ≤ A) :
    |localFunctional c x u| ≤ siteConstant c A := by
  rw [← Real.norm_eq_abs]
  exact (functional_cost c x b).value.trans
    ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))

theorem functional_change (c : ℝ) (x : SpatialSite N M) (a : ‖u‖ ≤ A) (b : ‖v‖ ≤ A) :
    |localFunctional c x u - localFunctional c x v| ≤ siteConstant c A * ‖u-v‖ := by
  have h (t : PairPath N M) (ht : t ∈ closedBall 0 A) :=
    functional_cost c x (mem_closedBall_zero_iff.mp ht)
  rw [← Real.norm_eq_abs]
  refine (convex_closedBall (0 : PairPath N M) A).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := localFunctional c x)
    (fun t ht => (h t ht).smooth.differentiableAt (by simp)) ?_
    (mem_closedBall_zero_iff.mpr b) (mem_closedBall_zero_iff.mpr a)
  intro t ht
  rw [← norm_iteratedFDeriv_one]
  exact ((h t ht).bound _).trans
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))

end Locality

end KSVacuum.Physical.MicroEuler

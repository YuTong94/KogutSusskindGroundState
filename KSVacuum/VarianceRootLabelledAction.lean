import KSVacuum.VarianceRootLabelledCoordinates
import KSVacuum.VarianceRootLabel

/-!
# Flat scalar-coordinate action and its mixed derivative bounds
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets
open Perturbed.Variance Perturbed.Variance.Roots
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (w : Window k) {d : ℕ} {A : Coefficient d} {α J C : ℝ}
    (q : Bounds w r C) (s : Controlled A α J) (p : 0 < α) (b : 0 ≤ J)
    (j : Fin r → P.MixedAxis) (i : Fin r) (L : ℕ)

def mixedRoot (w : Window k) (A : Coefficient d) (x : Vert N M T) :=
  P.jointRoot w A 1 x ∘ P.jointVector

theorem mixed_support {y z : P.MixedAxis → ℝ}
    (a : ∀ e, (Grid.torus n m l).dist (P.parentCell x) (P.mixSite e) ≤ L → y e = z e) :
    P.mixedRoot w (nearPart A (cutoff k L)) x y =
      P.mixedRoot w (nearPart A (cutoff k L)) x z := by
  apply P.near_action x w L
  · intro e he
    have h : P.mixParent y e = P.mixParent z e :=
      funext fun i => a (.inr (e,i)) ((torus_iff _ _).mpr he)
    simp only [mixed_coords,shiftedParent,h]
  intro i hi
  exact a (.inl i) hi.le

include q s p b

theorem mixedRoot_jet : ContDiffAt ℝ r (P.jointRoot w A 1 x) 0 :=
  P.joint_smooth w x q ((trivial n m l).mono (half_pos w.parent_pos).le)
    (by simpa using w.core_pos.le) (by simpa using w.radius_pos.le) s p b

theorem mixedRoot_smooth : ContDiffAt ℝ r (P.mixedRoot w A x) 0 :=
  (show ContDiffAt ℝ r (P.jointRoot w A 1 x) (P.jointVector 0) by
    rw [map_zero]
    exact P.mixedRoot_jet x w q s p b).comp 0 P.jointVector.contDiff.contDiffAt

theorem mixedRoot_entry : |entry (P.mixedRoot w A x) 0 j| ≤ unitCost r d α (rate k r C) * J :=
  ((entry_le j).trans (P.jointVector_cost (P.mixedRoot_jet x w q s p b))).trans
    (P.joint_bound w x q ((trivial n m l).mono (half_pos w.parent_pos).le)
      (by simpa using w.core_pos.le) (by simpa using w.radius_pos.le) s p b)

theorem mixedRoot_split :
    entry (P.mixedRoot w A x) 0 j =
      entry (P.mixedRoot w (nearPart A (cutoff k L)) x) 0 j +
      entry (P.mixedRoot w (farPart A (cutoff k L)) x) 0 j := by
  have a : P.mixedRoot w A x = P.mixedRoot w (nearPart A (cutoff k L)) x +
      P.mixedRoot w (farPart A (cutoff k L)) x := by
    funext y
    exact s.split (root x) p (cutoff k L) _
  rw [a]
  exact entry_add j (P.mixedRoot_smooth x w q (s.near _) p b)
    (P.mixedRoot_smooth x w q (s.far p _) (half_pos p) (by positivity))

theorem mixedRoot_far :
    |entry (P.mixedRoot w (farPart A (cutoff k L)) x) 0 j| ≤
      rootCost k r d α C J * exp (-(16*α)*L) := by
  refine (P.mixedRoot_entry x w q (s.far p _) (half_pos p) (by positivity) j).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (compress_rate p L P.east.large) b) (unitCost_nonneg _ _ _ (rate_nonneg _ _ _))).trans_eq ?_
  unfold rootCost
  ring

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.VarianceRootLabelledAction

/-!
# The compression exponent for mixed jets at identity, including parent legs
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

def flatRootPrice (w : Window k) (d : ℕ) (α J : ℝ) (r : ℕ) :=
  boundedOrders (actionPrice w d α J) r * exp (16*α)

theorem flatRoot_nonneg (w : Window k) (d : ℕ) (α J : ℝ) (r : ℕ) :
    0 ≤ flatRootPrice w d α J r :=
  mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (exp_pos _).le

include s p

theorem mixedRoot_value {o : ℕ} (hr : r ≤ o) :
    |entry (P.mixedRoot w A x) 0 j| ≤ flatRootPrice w d α J o := by
  refine (P.mixedRoot_entry x w (jetBound w r) s p (tensor_nonneg s) j).trans ?_
  exact ((le_max_left ..).trans (order_le hr (actionPrice w d α J))).trans
    (le_mul_of_one_le_right (sum_nonneg fun _ _ => abs_nonneg _)
      (one_le_exp_iff.mpr (by positivity)))

theorem mixedRoot_leg {o : ℕ} (hr : r ≤ o) :
    |entry (P.mixedRoot w A x) 0 j| ≤ flatRootPrice w d α J o *
      attenuate (Grid.torus n m l) (16*α) (P.parentCell x) (P.mixSite (j i)) := by
  let L := (Grid.torus n m l).dist (P.parentCell x) (P.mixSite (j i))
  change _ ≤ _ * exp (-(16*α)*L)
  have c := tensor_nonneg s
  by_cases e : L = 0
  · simpa only [e,Nat.cast_zero,mul_zero,exp_zero,mul_one] using
      P.mixedRoot_value x w s p j hr
  have z : entry (P.mixedRoot w (nearPart A (cutoff k (L-1))) x) 0 j = 0 := by
    apply entry_zero j (P.mixedRoot_smooth x w (jetBound w r) (s.near _) p c) i
    intro y z a
    apply P.mixed_support x w (L-1)
    intro t ht
    apply a t
    rintro rfl
    change L ≤ L-1 at ht
    omega
  rw [P.mixedRoot_split x w (jetBound w r) s p c j (L-1),z,zero_add]
  apply (P.mixedRoot_far x w (jetBound w r) s p c j (L-1)).trans
  refine (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (order_le hr (actionPrice w d α J))) (exp_pos _).le).trans_eq ?_
  rw [flatRootPrice,mul_assoc,← exp_add,Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one]
  congr 2
  ring

theorem mixedRoot_labelled (o : ℕ) :
    Labelled (Grid.torus n m l) P.mixSite (16*α) o (flatRootPrice w d α J o)
      0 (P.parentCell x) ∅ (P.mixedRoot w A x) :=
  ⟨⟨contDiffAt_infty.mpr (fun r => P.mixedRoot_smooth x w (jetBound w r) s p (tensor_nonneg s)),
    flatRoot_nonneg ..,fun _ hr _ => P.mixedRoot_value x w s p _ hr,
    fun _ hr j i => P.mixedRoot_leg x w s p j i hr⟩,by simp⟩

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.VarianceRootHaar
import KSVacuum.RectBulkSpatial

/-!
# Spatial derivative tests for the separate action and Haar summands
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : ‖u‖ ≤ w.core) (q : Bounds w r C) (p : 0 < α)
variable {d : ℕ} {A : Coefficient d} (s : Controlled A α J)

def representative (v : Vert n m l) : P.Scalar := (P.location_surjective v).choose

theorem representative_location : P.location (P.representative v) = v :=
  (P.location_surjective v).choose_spec

theorem representative_distance (i : P.Scalar) :
    P.scalarGrid.d (P.representative v) i = (P.siteDist v i : ℝ) := by
  change ((Grid.torus n m l).dist (P.location (P.representative v)) (P.location i) : ℝ) = _
  rw [P.representative_location]
  rfl

include p in
theorem representative_decay (j : Fin r → P.Scalar) (i : Fin r) :
    exp (-(16*α)*P.labelRadius v j) ≤
      attenuate P.scalarGrid (16*α) (P.representative v) (j i) := by
  rw [attenuate,P.representative_distance,exp_le_exp]
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (P.radius_member v j i))
    (neg_nonpos.mpr (by positivity))

def actionPrice (w : Window k) (d : ℕ) (α J : ℝ) (r : ℕ) :=
  max (unitCost r d α (rate k r (jetConstant w r)) * J)
    (rootCost k r d α (jetConstant w r) J)

def densityPrice (w : Window k) (α : ℝ) (r : ℕ) :=
  max (haarPrice k r (jetConstant w r)) (haarPrice k r (jetConstant w r)*exp (96*α))

theorem order_le {r n : ℕ} (hr : r ≤ n) (H : ℕ → ℝ) :
    H r ≤ boundedOrders H n :=
  (le_abs_self _).trans (single_le_sum (f := fun i => |H i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (by omega)))

include b h p

include s in
theorem action_test (n : ℕ) :
    Test u n (attenuate P.scalarGrid (16*α) (P.representative (P.parentCell x)))
      (boundedOrders (actionPrice w d α J) n) (P.rootAction w A V x) := by
  have c := tensor_nonneg s
  refine ⟨contDiffAt_infty.mpr (fun r => P.root_smooth x w (jetBound w r) b h s p c),
    sum_nonneg (fun _ _ => abs_nonneg _),?_,?_⟩
  · intro r hr j
    exact ((entry_le j).trans (P.root_bound x w (jetBound w r) b h s p c)).trans
      ((le_max_left ..).trans (order_le hr (actionPrice w d α J)))
  intro r hr j i
  let _ : NeZero r := ⟨by have := i.isLt; omega⟩
  exact (P.labeled_bound x w (jetBound w r) b h s p c j).trans
    (mul_le_mul ((le_max_right ..).trans (order_le hr (actionPrice w d α J)))
      (P.representative_decay _ p j i) (exp_pos _).le (sum_nonneg fun _ _ => abs_nonneg _))

theorem density_test (n : ℕ) (t : P.Star ⊕ P.Residual) :
    Test u n (attenuate P.scalarGrid (16*α) (P.representative (P.haarCell t)))
      (boundedOrders (densityPrice w α) n) (P.haarRoot w V t) := by
  have e (r : ℕ) := P.haar_short (jetBound w r) t
  refine ⟨contDiffAt_infty.mpr (fun r => (e r).smooth b h),
    sum_nonneg (fun _ _ => abs_nonneg _),?_,?_⟩
  · intro r hr j
    exact ((entry_le j).trans ((e r).bound b h)).trans
      ((le_max_left ..).trans (order_le hr (densityPrice w α)))
  intro r hr j i
  exact ((e r).tails p b h j).trans
    (mul_le_mul ((le_max_right ..).trans (order_le hr (densityPrice w α)))
      (P.representative_decay _ p j i) (exp_pos _).le (sum_nonneg fun _ _ => abs_nonneg _))

end KSVacuum.Haar.Forest.Rect.Mesh

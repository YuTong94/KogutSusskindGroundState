import KSVacuum.VarianceRootLogJacobi
import KSVacuum.VarianceRootSpatial

/-!
# Spatial estimates on the inverse matrices throughout the logarithmic path
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ} {k n : ℕ}
  {G : Hessian.Grid I} {Q : (I → ℝ) → Mat I} {P D : Mat I}
  {F Y : (I → ℝ) → I → ℝ} {α β B C V c M L R t : ℝ}
variable {H K : (I → ℝ) → Mat I} (geo : G.Growth V k) (v : 0 ≤ V)
  (e : 0 < α) (b : 0 ≤ B) (l : 0 ≤ L)

omit [DecidableEq I] in
theorem matrix_difference (a : MatrixTest G α n B x H) (d : MatrixTest G α n C x K) :
    MatrixTest G α n (B+C) x (fun y => H y - K y) := by
  intro i j
  rw [add_mul]
  exact root_sub (a i j) (d i j)

omit [DecidableEq I] in
theorem blend_test (a : MatrixTest G α n B x H) (d : MatrixTest G α n B x K)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    MatrixTest G α n B x (fun y => blend (H y) (K y) t) := by
  have y := (a.scale (1-t)).add (d.scale t)
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1,
    show (1-t)*B+t*B = B by ring] at y
  exact y

include v e b l in
omit [DecidableEq I] in
theorem curve_range (k n : ℕ) :
    0 < jacInvRate V α B L k n ∧ jacInvRate V α B L k n ≤ α/2 := by
  have p := half_pos e
  have q := decay_range (half_pos p) (lowerRate_bounds l).1
    (mul_nonneg b (price_nonneg v p k))
  have y := inv_rate q.1 n
  exact ⟨y.1,y.2.trans (q.2.trans (by linarith))⟩

theorem curve_inverse_cost (l : 0 ≤ L) (V α B : ℝ) (k n : ℕ) :
    0 ≤ jacCost V α B L k n :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) l).trans (inv_cost ..)

include geo v e b l

theorem curve_inverse (a : MatrixTest G (α/2) n B x H)
    (q : ∀ y, ‖y‖ ≤ L * ‖H x *ᵥ y‖) :
    MatrixTest G (jacInvRate V α B L k n) n (jacCost V α B L k n) x
      (fun y => (H y)⁻¹) := by
  have p := half_pos e
  have z := mul_nonneg b (price_nonneg v p k)
  have r := decay_range (half_pos p) (lowerRate_bounds l).1 z
  have g := geo.bound (H := H x) v p b (fun i j => (a i j).value)
  have w := nonsymmetric_inverse (half_pos p) z g l q (unit_of_lower q)
  have u : jacRate V α B L k ≤ α/2 := r.2.trans (by linarith)
  exact (a.weaken b u le_rfl le_rfl).inverse r.1 geo v b
    (mul_nonneg (by norm_num) l) (unit_of_lower q) w

def curveCost (V α B L : ℝ) (k n : ℕ) :=
  productCost V (jacInvRate V α B L k n) (jacCost V α B L k n) (B+B) k n

omit geo in
theorem curve_cost (k n : ℕ) : 0 ≤ curveCost V α B L k n :=
  productCost_nonneg (curve_range v e b l k n).1 v (curve_inverse_cost l ..) (add_nonneg b b) n

theorem curve_test (a : MatrixTest G (α/2) n B x H) (d : MatrixTest G (α/2) n B x K)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (q : ∀ y, ‖y‖ ≤ L * ‖blend (H x) (K x) t *ᵥ y‖) :
    MatrixTest G (jacInvRate V α B L k n / 8) n (curveCost V α B L k n) x
      (fun y => traceCurve (H y) (K y) t) := by
  have u := curve_range v e b l k n
  have w := curve_inverse geo v e b l (blend_test a d ht) q
  have z := (matrix_difference d a).weaken (add_nonneg b b) u.2 le_rfl le_rfl
  exact w.product u.1 geo v z (curve_inverse_cost l ..) (add_nonneg b b)

end KSVacuum.Perturbed.Variance.Roots

import KSVacuum.RectResponseExterior

/-!
# The minimizer response to distant and to small parent changes
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
variable {P} {c L M₀ ε η : ℝ} {S : ℕ} {i : P.Scalar}
  (b : Curvature V w.parent) (a : Curvature W w.parent)
  (p : 0 < α) (hu : ‖u‖ ≤ w.core)
  (o : Agree (P.location i) S V W)
  (d : P.Decays w 1 α B F) (s : P.Stable w 1 α C F)
variable (rad : R ≤ w.core)
  (v₀ : Well P.scalarGrid (2*α) c M₀ (multiplicity k*8) R L 3 (F V))
  (w₀ : Well P.scalarGrid (2*α) c M₀ (multiplicity k*8) R L 3 (F W))

include rad v₀ w₀ p

include b a d o in
theorem Decays.minimum :
    |Coordinates.point R (F V) i - Coordinates.point R (F W) i| ≤
      2 * B * Real.exp (-(decay (2*α) c M₀/2)*S) *
        sensitivity (2*α) c M₀ (multiplicity k*8) 3 := by
  have l := v₀.localized.range
  have y := w₀.basin.mem
  rw [mem_closedBall,dist_zero_right] at y
  exact v₀.response w₀ i le_rfl
    (mul_nonneg (mul_nonneg (by norm_num) d.nonneg) (Real.exp_pos _).le)
    (d.shift_exterior b a p (y.trans rad) o (half_pos l.1).le (by linarith [l.2]))

include s in
theorem Stable.minimum (q : Curvature V (w.parent/2)) (l : 0 ≤ ε) (r : ε ≤ w.chartSize)
    (t : ∀ i, dist (W i) (V i) ≤ ε) :
    ‖Coordinates.point R (F W) - Coordinates.point R (F V)‖ ≤
      sensitivity (2*α) c M₀ (multiplicity k*8) 3 * (C * (Rect.logCost*ε)) := by
  have y := v₀.basin.mem
  rw [mem_closedBall,dist_zero_right] at y
  apply w₀.movement v₀
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg s.nonneg (mul_nonneg
    Rect.logCost_pos.le l))).mpr
  intro j
  rw [Pi.sub_apply,Real.norm_eq_abs,← Coordinates.one,← Coordinates.one (f := F V)]
  exact s.compare p (y.trans rad) ![j] q l r t

end KSVacuum.Haar.Forest.Rect.Mesh

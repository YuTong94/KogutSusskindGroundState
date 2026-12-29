import KSVacuum.RectMarginRound

/-!
# The full regular fiber lies in a shrinking coordinate cube
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Metric StarBlock Atlas.ArrayChart
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (w : Window k) {u y : P.Scalar → ℝ} {δ ε : ℝ}
open Real

def tube (w : Window k) (V : Edge n m l → GroupQ) (δ : ℝ) :=
  P.bundle ⁻¹' P.good w V (chord δ)

theorem tube_measurable (b : Curvature V w.parent) (δ : ℝ) :
    MeasurableSet (P.tube w V δ) :=
  (P.good_meas V w b _).preimage P.bundle.continuous.measurable

theorem tube_round (p : 0 ≤ δ) (s : δ ≤ 2*π) :
    y ∈ P.tube w V δ ↔ P.bundle y ∈ coords w.free P.Residual ∧
      Round (P.fields w V (P.bundle y)) δ :=
  and_congr_right fun _ => (round_iff _ p s).symm

theorem good_outer (b : Curvature V w.parent) (δ : ℝ) :
    P.good w V δ ⊆ closedBall 0 (angleCost k * δ) := by
  intro y hy
  have z : P.residualLog (P.fields w V y) = y :=
    congrArg (fun z => z.2.2) (P.sheet_back 1 w (z := (V,y)) ⟨b,hy.1⟩)
  have c : Curvature (P.fields w V y) δ := hy.2
  rw [mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (angleCost_pos k).le c.nonneg)).mpr fun i => ?_
  exact (congrArg (fun v => ‖v i‖) z).symm.trans_le (P.free_log c i)

theorem tube_outer (b : Curvature V w.parent) (p : 0 ≤ δ) (s : δ ≤ 2*π) :
    P.tube w V δ ⊆ closedBall 0 (angleCost k * δ) := by
  intro y hy
  have h := P.good_outer V w b _ (show P.bundle y ∈ P.good w V (chord δ) from hy)
  rw [mem_closedBall,dist_zero_right,P.bundle_norm] at h
  rw [mem_closedBall,dist_zero_right]
  exact h.trans (mul_le_mul_of_nonneg_left ((chord_bounds p s).2.trans (half_le_self p)) (angleCost_pos k).le)

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.RectVariationClassical
import KSVacuum.RectGaugeBasin

/-!
# Unifying the near-field Lipschitz and far-field exponential estimates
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
variable {P} (d : P.Decays w r α B F) (s : P.Stable w r α C F) (p : 0 < α)
  {δ ε : ℝ} {L S : ℕ} (b : Curvature V δ) (h : ‖u‖ ≤ w.core)
  (j : Fin r → P.Scalar) (a : Fin r)

def Window.chartSize (w : Window k) :=
  min (Chart.width/8) (allowance w.parentRadius Rect.logCost)

theorem Window.chartSize_pos (w : Window k) : 0 < w.chartSize :=
  lt_min (div_pos Chart.width_pos (by norm_num)) (allowance_pos w.radius_pos _)

theorem Window.local_chart (w : Window k) (e : ε ≤ w.chartSize) (l : 0 ≤ ε) :
    ε < Chart.width/4 ∧ Rect.logCost * ε ≤ w.parentRadius :=
  ⟨(e.trans (min_le_left _ _)).trans_lt (by linarith [Chart.width_pos]),
    allowance_bound l (e.trans (min_le_right _ _))⟩

include s p h in
theorem Stable.compare (q : Curvature V (w.parent/2)) (l : 0 ≤ ε) (a : ε ≤ w.chartSize)
    (t : ∀ i, dist (W i) (V i) ≤ ε) :
    |entry (F W) u j - entry (F V) u j| ≤ C * (Rect.logCost*ε) := by
  obtain ⟨y,z⟩ := w.local_chart a l
  have e := increment_norm l t
  have f := s.change q h (e.trans z) (Y := 0) (by rw [norm_zero]; exact w.radius_pos.le) j
  rw [parent_recovers t y,shifted_zero,sub_zero] at f
  exact f.trans (mul_le_mul (mul_le_of_le_one_right s.nonneg
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))) e
    (norm_nonneg _) s.nonneg)

include d s b p h in
theorem aligned_estimate (x : Vert n m l)
    (f : FitsWindow n m l S) (lδ : δ ≤ w.parent)
    (q : 2*S*δ ≤ w.chartSize) (r₀ : P.siteDist x (j a) + L ≤ S) :
    |entry (F (changeFrame V (align V x))) u j - entry (F 1) u j| ≤
      2*B * Real.exp (-α*L) + C * (Rect.logCost * (2*S*δ)) := by
  have t := b.nonneg
  have z : 0 ≤ 2*S*δ := by positivity
  have y (i) : dist (clipped V x S i) ((1 : Edge n m l → GroupQ) i) ≤ 2*S*δ :=
    clipped_small V x b f i
  have e := (trivial n m l).mono (half_pos w.parent_pos).le
  have c := s.compare p h j e z q y
  obtain ⟨h₁,h₂⟩ := w.local_chart q z
  have a₁ := shifted_ok w e ((increment_norm z y).trans h₂)
  rw [parent_recovers y h₁] at a₁
  have a₂ := (curvature_frame (align V x)).mpr (b.mono lδ)
  have near : Near (P.siteDist x (j a)) x (P.location (j a)) := (torus_iff _ _).mp le_rfl
  have diff := d.exterior a₂ a₁ h j a L ((clipped_agree V x S).move near r₀)
  refine (abs_sub_le _ (entry (F (clipped V x S)) u j) _).trans (add_le_add (diff.trans ?_) c)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) d.nonneg)
  rw [Real.exp_le_exp]
  linarith [mul_nonneg p.le (Nat.cast_nonneg (α := ℝ) (diameter P.scalarGrid j))]

end KSVacuum.Haar.Forest.Rect.Mesh

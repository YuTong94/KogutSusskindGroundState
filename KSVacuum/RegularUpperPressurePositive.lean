import KSVacuum.RegularUpperPressureBox
import KSVacuum.RegularUpperLimit

/-!
# Positive finite partition functions on all rectangles
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
open scoped ENNReal
namespace MicroSlice
variable (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T]
  {a c : ℝ} (p : 0 < a) (q : 0 < c) (s : 36*(a*c) ≤ 1)
include p q s

theorem Z_positive : 0 < Z N M T a c := by
  unfold Z
  apply ENNReal.toReal_pos
  · rw [← pos_iff_ne_zero,lintegral_pos_iff_support (limit_borel p q s),
      Function.support_eq_univ (fun x => (limit_positive x p q s).ne'),measure_univ]
    exact zero_lt_one
  · have u (x : Edge N M T → GroupQ) :
        density (kernelLimit a c spatialPotential) x ≤
          historyExp (upperScalar a c * Fintype.card (Vert N M T)) :=
      (limit_upper x p q s).trans (historyExp_le.mpr (sub_le_self _
        (div_nonneg (mul_nonneg (exponent_pos q).le (wilson_nonneg x)) p.le)))
    have e := lintegral_mono (μ := product probability (Edge N M T)) u
    rw [lintegral_const,measure_univ,mul_one] at e
    exact (e.trans_lt (historyExp_ne _).lt_top).ne

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh

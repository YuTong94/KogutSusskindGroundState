import KSVacuum.RegularUpperTileWindow

/-!
# The rounded time periods lie strictly inside the reflection band
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open MicroSlice.Tile
namespace RunPlan
open Oscillator
variable {c x b : ℝ} {m N q n j r : ℕ} {hm : 1 < m} (θ : Threshold)
  (g : Weak.GridAt m hm N x b q) (hx : 0 < x) (hc : 0 < c) (h : ClockRoom c x)
  (p : 0 < r) (u : r ≤ 2)
include g hx hc h p u

theorem clock_band :
    4*(lowerLength c*x) + 65*b ≤ roundedCount θ c b x r*b ∧
      roundedCount θ c b x r*b ≤ upperLength θ c*x := by
  have t : 0 < c*b/x := div_pos (mul_pos hc g.cut.pos) hx
  have d := long_time θ hc hx g.cut.pos p
  have low := (mul_le_mul_of_nonneg_right
    ((le_div_iff₀' hc).mp (min_le_right ((1:ℝ)/2) (1/c))) hx.le).trans
      (one_mul x).le
  constructor
  · refine (lengths g hc h).trans ?_
    apply le_of_mul_le_mul_left _ hc
    unfold buffer
    linarith only [low,d]
  have z := (θ.time_bounds t).2.trans_le
    (add_le_add le_rfl (mesh_small g hc hx h.1))
  have w : (r:ℝ)*θ.rounded (c*b/x) ≤ 2*(θ.T+1) :=
    mul_le_mul (by exact_mod_cast u) z.le (zero_le_one.trans (θ.pos.trans (θ.time_bounds t).1))
      zero_le_two
  have f := (div_le_iff₀' hc).mp (le_max_right 1 (2*(θ.T+1)/c))
  have f' := mul_le_mul_of_nonneg_left (w.trans f) hx.le
  rw [← rounded_time θ hx] at f'
  unfold upperLength
  apply le_of_mul_le_mul_left _ hc
  linarith only [f']

theorem temporal_band (e : spacing m n (x/N) (j+1) = b) :
    Band (4*(lowerLength c*x)) (upperLength θ c*x) (65*b) (x/N)
      (roundedCount θ c b x r*n*m^j) := by
  have a : ((roundedCount θ c b x r*n*m^j:ℕ):ℝ)*(x/N) = roundedCount θ c b x r*b := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,← e]
    rw [spacing]
    ring
  unfold Band
  rw [a]
  exact clock_band θ g hx hc h p u

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh

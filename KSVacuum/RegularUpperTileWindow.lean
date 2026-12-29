import KSVacuum.CoverKernelRunRoom
import KSVacuum.CoverKernelRectBand

/-!
# Common physical margins for both weak-coupling clocks
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open MicroSlice.Tile
namespace RunPlan
open Oscillator
variable {c x b : ℝ} {m N q : ℕ} {hm : 1 < m} (θ : Threshold)

def lowerLength (c : ℝ) := buffer c/8
def upperLength (c : ℝ) := max 1 (2*(θ.T+1)/c)

theorem lowerLength_pos (hc : 0 < c) : 0 < lowerLength c :=
  div_pos (buffer_pos hc) (by norm_num)

theorem upperLength_pos (c : ℝ) : 0 < upperLength θ c :=
  zero_lt_one.trans_le (le_max_left _ _)

def ClockRoom (c x : ℝ) :=
  32*c ≤ Weak.R x^2 ∧ 130 ≤ buffer c * Weak.R x^2

theorem clockRoom_small (hc : 0 < c) : Weak.small (ClockRoom c) := by
  apply (Weak.log_large (max (32*c) (130/buffer c))).mono
  intro x _ _ h
  have p := (le_max_left ..).trans h
  have q := (le_max_right ..).trans h
  have r : Weak.R x ≤ Weak.R x^2 := by nlinarith only [p]
  exact ⟨(le_max_left ..).trans (q.trans r),
    (div_le_iff₀' (buffer_pos hc)).mp ((le_max_right ..).trans (q.trans r))⟩

variable (g : Weak.GridAt m hm N x b q) (hx : 0 < x) (hc : 0 < c) (h : ClockRoom c x)
include g hx hc h

omit hx in
theorem lengths : 4*(lowerLength c*x) + 65*b ≤ buffer c*x := by
  have p : 0 < Weak.R x^2 := (show 0 < 32*c by positivity).trans_le h.1
  have r := (le_div_iff₀ p).mp g.cut.le
  unfold lowerLength
  nlinarith only [mul_le_mul_of_nonneg_left r (buffer_pos hc).le,
    mul_le_mul_of_nonneg_right h.2 g.cut.pos.le]

theorem spatial_band [NeZero N] :
    Band (4*(lowerLength c*x)) (upperLength θ c*x) (65*b) (x/N) N := by
  have p : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  unfold Band
  rw [mul_div_cancel₀ _ p.ne']
  exact ⟨(lengths g hc h).trans (mul_le_of_le_one_left hx.le
    ((min_le_left _ _).trans (by norm_num : (1:ℝ)/2 ≤ 1))),
    le_mul_of_one_le_left hx.le (le_max_left _ _)⟩

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh

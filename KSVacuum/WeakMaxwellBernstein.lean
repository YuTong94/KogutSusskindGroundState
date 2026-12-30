import KSVacuum.WeakMaxwellTransportMatrix

/-!
# The specified C⁴ smoothing in Bernstein form
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate

def bernstein (z : ℝ) :=
  ∑ j ∈ range 11, (Nat.choose 10 j : ℝ) * z^j * (1-z)^(10-j) * max (j/10-1/2 : ℝ) 0

theorem bernstein_eq (z : ℝ) : bernstein z = z^5 * Smoothing.factor z := by
  norm_num [bernstein,Finset.sum_range_succ,Nat.choose,Smoothing.factor]
  ring

theorem smoothing_middle {t : ℝ} (lo : 9/20 ≤ t) (hi : t ≤ 11/20) :
    Smoothing.denom t = 1/2 + 1/10 * bernstein (10*t-9/2) := by
  rw [Smoothing.denom,Smoothing.ramp_middle (by linarith) (by linarith),bernstein_eq]
  ring

def denominator (t : ℝ) :=
  if t ≤ 9/20 then 1/2 else if 11/20 ≤ t then t
  else 1/2 + 1/10 * bernstein (10*t-9/2)

theorem denominator_eq (t : ℝ) : denominator t = Smoothing.denom t := by
  unfold denominator
  split
  · exact (Smoothing.denom_low ‹_›).symm
  split
  · exact (Smoothing.denom_high ‹_›).symm
  exact (smoothing_middle (by linarith) (by linarith)).symm

end KSVacuum.Physical.FixedBox.Fundamental

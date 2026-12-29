import KSVacuum.RegularUpperFaces

/-!
# The inverse spacings are separated by sixteen after two hundred levels
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

variable (s : t.Spacings z) (p : 0 < z 0)
include s p

theorem doubling (a : j + r ≤ n) : 2^r * z j ≤ z (j+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) zero_le_two).trans (t.twice s p a)

theorem spacing_gap (b : i ≤ n) (g : j + 200 ≤ i) :
    16 * z i ^ (-Scales.q) ≤ z j ^ (-Scales.q) := by
  have h := t.positive s p (show j ≤ n by omega)
  have d := (t.doubling s p (g.trans b)).trans (t.growing s p g b)
  have e := rpow_le_rpow_of_nonpos (by positivity : 0 < 2^200 * z j) d
    (show -Scales.q ≤ 0 by norm_num [Scales.q])
  rw [mul_rpow (by positivity) h.le,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    show ((200:ℕ):ℝ) * -Scales.q = -((4:ℕ):ℝ) by norm_num [Scales.q],
    rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast] at e
  linarith only [e]

/-- Absorb the loss of eight powers of the current rooted probability
in half the exponential gain from a specified earlier face. -/
theorem exception_cost (b : i ≤ n) (g : j + 200 ≤ i) (k : 0 < κ)
    (q : Scales.tail κ (z i) ≤ P) :
    Scales.tail κ (z j) ≤ P^8 * Scales.tail (κ/2) (z j) := by
  have v : 0 < Scales.tail κ (z i) := exp_pos _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.le q 8) (exp_pos _).le)
  unfold Scales.tail
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (t.spacing_gap s p b g) k.le]

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh

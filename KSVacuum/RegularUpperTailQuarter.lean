import KSVacuum.RegularUpperTailSum

/-!
# Uniform one-quarter bounds on the two terms in the failure recursion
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

def TailReady (δ V₀ b : ℝ) :=
  Scales.constant (δ/2) 1 * b ≤ 1/4 ∧ faceLossPrice (δ/2/2) * V₀ * b ≤ 1/4

theorem tail_ready (δ V₀ : ℝ) : Weak.small (TailReady δ V₀) := by
  have a (K : ℝ) : Weak.small (fun b => K * b ≤ 1/4) := by
    simpa only [pow_zero,mul_one,rpow_one] using
      Weak.eventual_decay zero_lt_one K 0 (by norm_num : (0:ℝ) < 1/4)
  exact (a _).and (a _)

theorem first_quarter {x b : ℝ} {J : ℕ} (e : 0 < J) (w : 0 < x) (u : x ≤ b) (k : 0 < δ)
    (h : Scales.constant (δ/2) 1 * b ≤ 1/4) (a : Scales.tail (δ/2) x ≤ P) :
    exp (-δ * J * x ^ (-Scales.q)) ≤ P^J * (1/4) := by
  have t : 0 < Scales.tail (δ/2) x := exp_pos _
  have d : Scales.tail (δ/2) x ≤ 1/4 := by
    have q := Scales.tail_le (half_pos k) w 1
    rw [pow_one] at q
    exact q.trans ((mul_le_mul_of_nonneg_left u (Scales.constant_pos (half_pos k) 1).le).trans h)
  have f : exp (-δ * J * x ^ (-Scales.q)) =
      (Scales.tail (δ/2) x)^J * (Scales.tail (δ/2) x)^J := by
    rw [Scales.tail,← exp_natCast_mul,← exp_add]
    exact congrArg exp (by ring)
  rw [f]
  exact mul_le_mul (pow_le_pow_left₀ t.le a J)
    ((pow_le_of_le_one t.le (d.trans (by norm_num)) e.ne').trans d) (pow_nonneg t.le _)
    (pow_nonneg (t.le.trans a) _)

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

variable (s : t.Spacings z) (p : 0 < z 0)
include s p

theorem sum_quarter (b : i ≤ n) (k : 0 < δ)
    (vol : (t.level n).sites * z n ^ 3 ≤ V₀)
    (a : faceLossPrice (δ/2/2) * V₀ * z n ≤ 1/4) :
    ∑ j ∈ Finset.range (i+1), 9 * (t.level j).sites * Scales.tail (δ/2/2) (z j) ≤ 1/4 := by
  refine (t.face_sum s p b (half_pos (half_pos k))).trans (le_trans ?_ a)
  rw [pow_succ,← mul_assoc,mul_assoc (faceLossPrice _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left vol (faceLossPrice_pos (half_pos (half_pos k))).le)
    (t.positive s p le_rfl).le

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh

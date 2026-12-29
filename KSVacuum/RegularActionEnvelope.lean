import KSVacuum.RegularActionWilson

/-!
# A summable exponential envelope for all curvature windows on a periodic grid
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Finset Real Folding
variable {N M T : ℕ} (U : Edge N M T → GroupQ) (x : Vert N M T)
  (i j : Fin 3) {r : ℕ} {δ γ : ℝ}

def profile (γ : ℝ) (r : ℕ) := exp (-γ * r) * (2*(r:ℝ)+1)^3

def budget (γ : ℝ) := ∑' n, profile γ n

theorem budget_nonneg : 0 ≤ budget γ := tsum_nonneg fun _ => by unfold profile; positivity

theorem profile_sum (h : 0 < γ) : Summable (profile γ) := by
  have q := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 3 h)
  refine Summable.of_nonneg_of_le (fun _ => by unfold profile; positivity) (fun n => ?_)
    ((q.mul_right (exp γ)).mul_right 8)
  rw [profile,Nat.cast_add,Nat.cast_one,mul_assoc _ _ (exp γ),← exp_add,
    show -γ * ((n:ℝ)+1) + γ = -γ * n by ring]
  rw [mul_comm _ (exp _),mul_assoc,show ((n:ℝ)+1)^3 * 8 = (2*n+2:ℝ)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : 2*(n:ℝ)+1 ≤ 2*n+2) 3) (exp_pos _).le

def window (γ : ℝ) (r : ℕ) := exp (-γ * r) * windowSum (squares U) r x

def envelope (γ : ℝ) := ∑' n, window U x γ n

theorem window_nonneg : 0 ≤ window U x γ r :=
  mul_nonneg (exp_pos _).le ((squares_nonneg U x).trans (window_member (squares_nonneg U) (.refl _)))

theorem envelope_nonneg : 0 ≤ envelope U x γ := tsum_nonneg fun _ => window_nonneg U x

variable [NeZero N] [NeZero M] [NeZero T]

theorem window_mass (r : ℕ) :
    ∑ x, window U x γ r = profile γ r * ∑ x, squares U x := by
  simp only [window,← Finset.mul_sum,window_total,profile,mul_assoc]

theorem window_sum (p : 0 < γ) : Summable (window U x γ) := by
  apply Summable.of_nonneg_of_le (fun _ => window_nonneg U x) _
    ((profile_sum p).mul_right (∑ x, squares U x))
  intro r
  rw [← window_mass]
  exact single_le_sum (f := fun z => window U z γ r) (fun z _ => window_nonneg U z) (mem_univ x)

theorem envelope_mass (p : 0 < γ) :
    ∑ x, envelope U x γ = budget γ * ∑ x, squares U x := by
  unfold envelope budget
  rw [← Summable.tsum_finsetSum (fun x _ => window_sum U x p),← tsum_mul_right]
  exact tsum_congr fun n => window_mass U n

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

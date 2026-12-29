import KSVacuum.RectMarginDepth

/-!
# Spacing thresholds for the chart, the Taylor error and the exponential tail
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
variable {α A γ J B z ρ μ E H : ℝ}
variable (hz : 0 < z) (hρ : 0 < ρ) (hμ : 0 < μ) (hE : 0 ≤ E) (bB : 0 < B)
open Weak (η eta_pos)
variable {C a : ℝ}

theorem power_small (ha : 0 < a) (C : ℝ) (e : 0 < ε) :
    Weak.small fun z => C * z^a ≤ ε := by
  simpa only [pow_zero,mul_one] using Weak.eventual_decay ha C 0 e

theorem child_small (ρ : ℝ) (e : 0 < ε) :
    Weak.small fun z => threshold ρ z ≤ ε :=
  power_small eta_pos ρ e

theorem parent_small (k : ℕ) (ρ : ℝ) (e : 0 < ε) :
    Weak.small fun z => threshold ρ (k*z) ≤ ε := by
  apply (power_small eta_pos ((k:ℝ)^η * ρ) e).mono
  intro x hx _ h
  rwa [threshold_mul hx,threshold,← mul_assoc]

theorem box_small (k : ℕ) (hμ : 0 < μ) (hρ : 0 < ρ) (e : 0 < ε) :
    Weak.small fun z => 2*((logBox μ z:ℝ)+10)*threshold ρ (k*z) ≤ ε := by
  have h : 0 ≤ 2 * (k:ℝ)^η * ρ := by positivity
  apply (logBox_decay hμ h 1 eta_pos e).mono
  intro x hx _ t
  rw [threshold_mul hx,threshold]
  exact (show _ = 2 * (k:ℝ)^η * ρ * ((logBox μ x:ℝ)+10)^1 * x^η by ring).trans_le t

theorem square_small (k : ℕ) (hμ : 0 < μ) (hρ : 0 < ρ) (hC : 0 ≤ C) (e : 0 < ε) :
    Weak.small fun z => C * (((logBox μ z:ℝ)+10)*threshold ρ (k*z))^2 ≤ ε * threshold ρ z := by
  have h : 0 ≤ C * ((k:ℝ)^η * ρ)^2 := by positivity
  apply (logBox_relative hμ hρ h 2 (show η < η+η from lt_add_of_pos_right _ eta_pos) e).mono
  intro x hx _ t
  rw [threshold_mul hx,threshold]
  rw [rpow_add hx] at t
  exact le_trans (le_of_eq (by ring)) t

theorem box_tail (hμ : 0 < μ) (hρ : 0 < ρ) (hC : 0 ≤ C) (e : 0 < ε) :
    Weak.small fun z => C * Real.exp (-μ * logBox μ z) ≤ ε * threshold ρ z := by
  apply (logBox_relative hμ hρ hC 0 (show η < (5:ℕ) by unfold Weak.η; norm_num) e).mono
  intro x hx _ t
  rw [pow_zero,mul_one,rpow_natCast] at t
  exact (mul_le_mul_of_nonneg_left (logBox_exp hμ hx) hC).trans t

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.RectMarginRatio

/-!
# Logarithmic tree windows and the fifth-power cutoff error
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

def logBox (μ z : ℝ) := ⌈5/μ * Weak.R z⌉₊

theorem logBox_exp (hμ : 0 < μ) (hz : 0 < z) :
    Real.exp (-μ * logBox μ z) ≤ z^5 := by
  have a := mul_le_mul_of_nonpos_left (Nat.le_ceil (5/μ * Weak.R z)) (neg_nonpos.mpr hμ.le)
  apply (exp_le_exp.mpr a).trans_eq
  rw [Weak.R,one_div,log_inv,show -μ * (5/μ * -log z) = 5 * log z by field_simp]
  simpa only [Nat.cast_ofNat,exp_log hz] using (exp_natCast_mul 5 (log z))

theorem logBox_size (hμ : 0 < μ) (h : 1 ≤ Weak.R z) :
    (logBox μ z:ℝ) + 10 ≤ (5/μ+11) * Weak.R z := by
  have u : 0 ≤ 5/μ * Weak.R z := mul_nonneg (by positivity) (zero_le_one.trans h)
  unfold logBox
  linarith only [h,Nat.ceil_lt_add_one u]

theorem logBox_decay (hμ : 0 < μ) (hC : 0 ≤ C) (r : ℕ) (ha : 0 < a) (e : 0 < ε) :
    Weak.small fun z => C * ((logBox μ z:ℝ)+10)^r * z^a ≤ ε := by
  apply ((Weak.log_large 0).and (Weak.eventual_decay ha (C*(5/μ+11)^r) r e)).mono
  rintro x hx _ ⟨u,v⟩
  refine le_trans ?_ v
  rw [mul_assoc C ((5/μ+11)^r),← mul_pow]
  have k := logBox_size hμ ((le_max_left _ _).trans u)
  gcongr

theorem logBox_relative (hμ : 0 < μ) (hρ : 0 < ρ) (hC : 0 ≤ C) (r : ℕ)
    (ha : η < a) (e : 0 < ε) :
    Weak.small fun z => C * ((logBox μ z:ℝ)+10)^r * z^a ≤ ε * threshold ρ z := by
  apply (logBox_decay hμ hC r (sub_pos.mpr ha) (mul_pos e hρ)).mono
  intro x hx _ h
  have t := mul_le_mul_of_nonneg_right h (rpow_nonneg hx.le η)
  rwa [mul_assoc _ (x^(a-η)),← rpow_add hx,sub_add_cancel,mul_assoc ε,← threshold] at t

end KSVacuum.Haar.Forest.Rect.Mesh

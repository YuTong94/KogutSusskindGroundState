import KSVacuum.RegularUpperCompactCosts
import KSVacuum.RectMarginPrices

/-!
# Rounding the cell scale for the coarse frame
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop

def cells (δ : ℝ) := ⌊1/√δ⌋₊

theorem cell_scale {δ : ℝ} (p : 0 < δ) (h : δ ≤ 1) :
    0 < cells δ ∧ (cells δ : ℝ)^2*δ ≤ 1 ∧ 1 ≤ 4*(cells δ : ℝ)^2*δ := by
  have t := sqrt_pos.mpr p
  have t₁ : √δ ≤ 1 := (sqrt_le_left zero_le_one).mpr (by simpa using h)
  have e : (1:ℝ) ≤ 1/√δ := (one_le_div t).mpr t₁
  have u : (1:ℕ) ≤ cells δ := Nat.le_floor (by simpa using e)
  have v : (1:ℝ) ≤ cells δ := by exact_mod_cast u
  have a : (cells δ:ℝ)*√δ ≤ 1 := (le_div_iff₀ t).mp (Nat.floor_le (by positivity))
  have b : 1 ≤ (2*cells δ)*√δ := (div_le_iff₀ t).mp
    ((Nat.lt_floor_add_one (1/√δ)).le.trans (by unfold cells at v ⊢;linarith only [v]))
  have g := pow_le_pow_left₀ (by positivity) a 2
  have f := pow_le_pow_left₀ zero_le_one b 2
  rw [mul_pow,sq_sqrt p.le,one_pow] at g
  rw [mul_pow,mul_pow,sq_sqrt p.le,one_pow] at f
  exact ⟨u,g,by linarith only [f]⟩

theorem frame_cost {δ : ℝ} (p : 0 < δ) (h : δ ≤ 1) (C : ℝ) :
    (C/cells δ)^2 ≤ 4*C^2*δ := by
  obtain ⟨u,_,v⟩ := cell_scale p h
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg C)]

open Weak (η eta_pos)

theorem angle_bounds (p : 0 < b) (q : b ≤ 1) :
    b ≤ threshold 1 b ∧ threshold 1 b ≤ 1 := by
  rw [threshold,one_mul]
  refine ⟨?_,rpow_le_one p.le q eta_pos.le⟩
  simpa using rpow_le_rpow_of_exponent_ge p q (show η ≤ 1 by unfold Weak.η;norm_num)

variable {ρ : ℝ}

theorem angle_scaled (p : 0 < b) (q : b ≤ 1) (t : 0 < ρ) (e : ρ ≤ 1) :
    ρ*b ≤ threshold ρ b ∧ threshold ρ b ≤ threshold 1 b := by
  have g : threshold ρ b = ρ * threshold 1 b := by rw [threshold,threshold,one_mul]
  rw [g]
  exact ⟨mul_le_mul_of_nonneg_left (angle_bounds p q).1 t.le,
    mul_le_of_le_one_left (threshold_pos zero_lt_one p).le e⟩

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh

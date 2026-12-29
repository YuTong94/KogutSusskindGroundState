import KSVacuum.CoverKernelRunShrink

/-!
# The two rounded periods of the existing weak-scale experiment
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RunPlan
variable {N q l m n j i : ℕ} {hm : 1 < m} {x z b : ℝ}
open Oscillator
variable {c : ℝ} (θ : Threshold) {r : ℕ}

def roundedCount (c b x : ℝ) (r : ℕ) := θ.periods (c*b/x)*r

theorem rounded_pos (hc : 0 < c) (hx : 0 < x) (hb : 0 < b) (p : 0 < r) :
    0 < roundedCount θ c b x r :=
  Nat.mul_pos (θ.allowed (by positivity : 0 < c*b/x)).1 p

theorem rounded_multiple (c b x : ℝ) (r : ℕ) : 32 ∣ roundedCount θ c b x r :=
  dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem rounded_time (hx : 0 < x) (c b : ℝ) (r : ℕ) :
    c*b*roundedCount θ c b x r = x * (r * θ.rounded (c*b/x)) := by
  unfold roundedCount Oscillator.Threshold.rounded
  rw [Nat.cast_mul]
  field_simp

theorem long_time (hc : 0 < c) (hx : 0 < x) (hb : 0 < b) (p : 0 < r) :
    x ≤ c*b*roundedCount θ c b x r := by
  rw [rounded_time θ hx]
  exact le_mul_of_one_le_right hx.le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast p)
      (θ.pos.trans (θ.time_bounds (by positivity : 0 < c*b/x)).1))

theorem mesh_small (g : Weak.GridAt m hm N x b q) (hc : 0 < c)
    (hx : 0 < x) (w : 32*c ≤ Weak.R x^2) : 32*(c*b/x) ≤ 1 := by
  have u : 0 < Weak.R x^2 := lt_of_lt_of_le (by positivity) w
  rw [← mul_div_assoc,div_le_iff₀ hx,one_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right w g.cut.pos.le).trans ((le_div_iff₀' u).mp g.cut.le)

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.CoverKernelThermalInput

/-!
# The fine-mesh inequalities required for both Gaussian comparisons
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab

open TimeRing Mesh.RunPlan ScheduledRun Mesh.MicroSlice

variable {m : ℕ} (hm : 1 < m) {θ : Oscillator.Threshold} {c : ℝ}
  (v : Mesh.MicroSlice.Parameters m c) (p : Weak.Constants m θ c) {J : ℝ}

structure FineGrid (m : ℕ) (c x : ℝ) : Prop where
  log : 1 ≤ Weak.R x
  clock : 96*m*c ≤ Weak.R x^2

theorem fine_grid (m : ℕ) (e : 0 < c) : Weak.small (FineGrid m c) := by
  apply (Weak.log_large (√(96*m*c))).mono
  intro x _ _ h
  have k := pow_le_pow_left₀ (sqrt_nonneg _) ((le_max_right _ _).trans h) 2
  rw [sq_sqrt (by positivity)] at k
  exact ⟨(le_max_left _ _).trans h,k⟩

namespace FineGrid
variable {hm} {x : ℝ} {N : ℕ} (f : FineGrid m c x) (hc : 0 < c) (hx : 0 < x)
  (g : Weak.Split m hm N x)
include f hc hx

theorem delay : 96*m*(c*g.b/x) ≤ 1 := by
  have t := Nat.zero_lt_of_lt hm
  have h : 0 < Weak.R x^2 := lt_of_lt_of_le (by positivity) f.clock
  rw [← mul_div_assoc,div_le_iff₀ hx,one_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right f.clock g.grid.cut.pos.le).trans
    ((le_div_iff₀' h).mp g.grid.cut.le)

theorem small : 32*(c*g.b/x) ≤ 1 := by
  have k : (1:ℝ) < m := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_right (by linarith : (32:ℝ) ≤ 96*m)
    (div_pos (mul_pos hc g.grid.cut.pos) hx).le).trans (f.delay hc hx g)

theorem fine : Oscillator.Mesh.Fine m (c*g.b/x) := by
  have e := f.small hc hx g
  have l : c*g.b/x ≤ 1 := by linarith
  refine ⟨l,?_⟩
  rw [sq,← mul_assoc]
  have z := div_pos (mul_pos hc g.grid.cut.pos) hx
  exact (mul_le_mul_of_nonneg_right (f.delay hc hx g) z.le).trans ((one_mul _).le.trans l)

end FineGrid

end KSVacuum.Haar.Forest.Rect.Slices

import KSVacuum.RegularUpperTileClocks
import KSVacuum.CoverKernelFineRegular
import KSVacuum.RegularUpperPressureKernel

/-!
# Physical lengths and measurable sampled weights on a scheduled run
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {N l m n j i : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}
namespace ScheduledRun
variable (a : ScheduledRun g l n j) [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
local notation "t₀" => (a.plan.run hc sf r₀ small)
local notation "s₀" => (spacing m n (x/N))

variable (hx : 0 < x) (sm : 36*(x/N*c) ≤ 1)

include hx sm in
theorem walk_measurable :
    Measurable (((t₀).level 0).kernelDensity (x/N)) := by
  have p : 0 < x/N := div_pos hx (Nat.cast_pos.mpr (NeZero.pos _))
  exact MicroSlice.density_measurable (Physical.PW.Micro.spatial_continuous p hc sm).measurable

include a hx

theorem first_spacing : m*(x/N) ≤ x/Weak.R x^2 := by
  have p : 0 < x/N := div_pos hx (Nat.cast_pos.mpr (NeZero.pos _))
  refine le_trans ?_ g.grid.cut.le
  rw [← a.last_spacing,spacing]
  refine mul_le_mul_of_nonneg_right ?_ p.le
  have h : (1:ℝ) ≤ m := by exact_mod_cast a.plan.m_pos
  exact (show (m:ℝ) ≤ n by exact_mod_cast a.plan.lower).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h))

variable {θ : Oscillator.Threshold} {r : ℕ} (h : ClockRoom c x)
  (e : l = roundedCount θ c g.b x r) (p : 0 < r) (u : r ≤ 2)
include hc h e p u

theorem clock_lengths :
    2*(lowerLength c*x) ≤ N*(x/N) ∧
      2*(lowerLength c*x) ≤ ((l*n*m^j:ℕ):ℝ)*(x/N) ∧
      lowerLength c*x ≤ g.L*g.b ∧ lowerLength c*x ≤ l*g.b := by
  have g₀ := (spatial_band θ g.grid hx hc h).1
  have g₁ := (temporal_band θ g.grid hx hc h p u a.last_spacing).1
  rw [← e] at g₁
  have v := weak_width a.plan hc hx
    (by rw [duration,a.last_spacing,e];exact long_time θ hc hx g.grid.cut.pos p)
  rw [a.last_spacing] at v
  have pos := mul_pos (lowerLength_pos hc) hx
  have q : lowerLength c*x ≤ RunPlan.buffer c*x := by
    unfold lowerLength
    linarith only [mul_pos (RunPlan.buffer_pos hc) hx]
  exact ⟨by linarith only [g₀,g.grid.cut.pos,pos],by linarith only [g₁,g.grid.cut.pos,pos],
    q.trans v.1,q.trans v.2⟩

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices

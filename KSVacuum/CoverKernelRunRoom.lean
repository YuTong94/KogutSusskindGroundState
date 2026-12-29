import KSVacuum.CoverKernelRunRounded
import KSVacuum.CoverKernelRunRanges

/-!
# Terminal lengths and the sixth-power site bound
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

def buffer (c : ℝ) := min (1/2) (1/c)

theorem buffer_pos (hc : 0 < c) : 0 < buffer c := by unfold buffer; positivity

theorem with_time (a : RunPlan N q q m n j) (hc : 0 < c) (hx : 0 < x)
    (hb : 0 < b) (p : 0 < r) :
    RunPlan N q (roundedCount θ c b x r) m n j :=
  ⟨a.q_pos,rounded_pos θ hc hx hb p,a.spatial,
    (show 2 ∣ 32 by decide).trans (rounded_multiple ..),a.large,a.lower,a.upper,a.pitch⟩

theorem weak_width (a : RunPlan N q l m n j) (hc : 0 < c) (hx : 0 < x)
    (time : x ≤ duration j l c (spacing m n (x/N))) :
    buffer c * x ≤ q * spacing m n (x/N) (j+1) ∧
    buffer c * x ≤ l * spacing m n (x/N) (j+1) := by
  apply a.dimensions hc hx
  · rw [← mul_assoc]
    exact mul_le_of_le_one_left hx.le (by
      unfold buffer
      linarith only [min_le_left ((1:ℝ)/2) (1/c)])
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left hx.le ((le_div_iff₀' hc).mp (min_le_right ..))).trans time

variable (a : RunPlan N q l m n j)
variable [NeZero N] {B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem site_bound (g : Weak.GridAt m hm N x b q) (hx : 0 < x)
    (w : 32*c ≤ Weak.R x^2) (h : l ≤ 2*θ.periods (c*b/x)) :
    ((a.run hc sf r₀ small).level (j+1)).sites ≤ (2*(θ.T+1)*m^3/c) * Weak.R x^6 := by
  have d := a.terminal_counts hc sf r₀ small
  rw [GridLevel.site_count,d.1,d.2.1,d.2.2.1]
  simpa only [Nat.cast_mul,Nat.cast_pow,pow_two] using
    g.vertex_bound θ hx hc (mesh_small g hc hx w) h

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.CoverKernelRunTime
import KSVacuum.RootedJetGridBothRanges
import KSVacuum.TerminalGrid

/-!
# From physical side lengths to terminal lower bounds
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}

namespace RunPlan
variable (a : RunPlan N q l m n j)
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

variable {s : ℕ → ℝ} {x y : ℝ}

theorem final_length (h : y ≤ q * s (j+1)) (u : y ≤ l * s (j+1)) :
    ((a.run hc sf r₀ small).level (j+1)).Length (s (j+1)) y := by
  have d := a.terminal_counts hc sf r₀ small
  rw [GridLevel.Length,d.1,d.2.1,d.2.2.1]
  exact ⟨h,h,u⟩

omit [NeZero N] in
include a in
theorem final_width (hx : 0 < x) :
    x ≤ 2 * (q * spacing m n (x/N) (j+1)) := by
  have e := Plan.first_width a.initial hx
  rw [show a.initial.pitch = n from a.pitch,Nat.cast_mul,Nat.cast_pow] at e
  rw [spacing]
  linarith only [e]

omit [NeZero N] in
include a hc in
theorem dimensions (hx : 0 < x) (h : 2*y ≤ x)
    (u : c*y ≤ duration j l c (spacing m n (x/N))) :
    y ≤ q * spacing m n (x/N) (j+1) ∧ y ≤ l * spacing m n (x/N) (j+1) := by
  refine ⟨by linarith only [h,a.final_width hx],?_⟩
  apply le_of_mul_le_mul_left _ hc
  unfold duration at u
  linarith only [u]

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh

import KSVacuum.RegularActionRange
import KSVacuum.RestrictedAction

/-!
# The effective terminal action has a uniform floor and a local ceiling
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ z x S E H : ℝ}
  {U : GridLevel X Y c B β} {G : Entries}
  {φ : U.Links → ℝ≥0∞} (h : U.Tracked ρ z G S E φ)
  (r : U.TraceData) (p : 0 < α) (b : 0 < z) (d : Series.Admissible G α A)
  (w : ReadyBounds α A B β ρ z)

def terminalCost (α A B β H : ℝ) :=
  H + max (correctionPrice α A) (upperPrice α A (rateOf β) (matrixPrice B β))

theorem terminalCost_nonneg (u : 0 ≤ H) : 0 ≤ terminalCost α A B β H :=
  add_nonneg u ((correctionPrice_nonneg ..).trans (le_max_left ..))

theorem box_small (e : x^2 ≤ √z) {y : U.Links}
    (a : y ∈ box (Rect.Edge U.N U.M U.T) x) : y ∈ U.smallLinks z := by
  intro i
  rw [dist_repr,map_one]
  exact (le_of_lt (a i (Set.mem_univ _))).trans e

variable (q : E ≤ H * U.sites)
include h r p b d w q

theorem cost_floor (y : U.Links) (a : y ∈ U.good ρ z) :
    -(terminalCost α A B β H * U.sites) ≤ S - log (φ y).toReal := by
  have v := r.action p d b w y a
  have u : 0 ≤ coefficient (8192*B) * wilson y / z :=
    div_nonneg (mul_nonneg (coefficient_pos (mul_pos (by norm_num) r.rate.positive)).le
      (wilson_nonneg y)) b.le
  have l := (abs_le.mp (h.log_bound a)).2
  rw [terminalCost,add_mul]
  have k := mul_le_mul_of_nonneg_right
    (le_max_left (correctionPrice α A) (upperPrice α A (rateOf β) (matrixPrice B β))) U.sites_nonneg
  linarith only [v,u,l,k,q]

theorem cost_ceiling (y : U.Links) (a : y ∈ U.smallLinks z) :
    S - log (φ y).toReal ≤ terminalCost α A B β H * U.sites := by
  have v : U.energy G z y ≤ upperPrice α A (rateOf β) (matrixPrice B β) * U.sites :=
    (le_abs_self _).trans (action_link p b w.1 d r.positive r.assignment a)
  have l := (abs_le.mp (h.log_bound (U.smallLinks_good w.2.1 a))).1
  rw [terminalCost,add_mul]
  have k := mul_le_mul_of_nonneg_right
    (le_max_right (correctionPrice α A) (upperPrice α A (rateOf β) (matrixPrice B β))) U.sites_nonneg
  linarith only [v,l,k,q]

end KSVacuum.Haar.Forest.Rect.Slices

import KSVacuum.WeakMaxwellPrices
import KSVacuum.VarianceSymmetryTerminal
import KSVacuum.CoverKernelThermalMesh
import KSVacuum.CoverKernelThermalPowers

/-!
# A single chart constant for the Maxwell lower bound and all neglected actions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab
open TimeRing Mesh.RunPlan Mesh.MicroSlice
open Weak Twisted

namespace ThermalCost
variable {m : ℕ} {c : ℝ} (v : Mesh.MicroSlice.Parameters m c) (θ : Oscillator.Threshold)

def vertices (m : ℕ) (c : ℝ) (θ : Oscillator.Threshold) :=
  2*(θ.T+1)*(m:ℝ)^3/c

def multiplier (m : ℕ) := (4*Real.pi*(m:ℝ)^4)^3*m

def baseCharge :=
  4*(v.H + windowCharge (standardWindows m (Nat.zero_lt_of_lt (show 1 < m by
    have := v.large
    omega))) v.α v.A (scale c) v.β 1)

def words := wordPrice v.β (scale c) * vertices m c θ

def combined :=
  (|baseCharge v| + terminalPrice v.α v.A 1) * vertices m c θ +
    words v θ * cutPrice * multiplier m

/-- These three charges control the Maxwell sector, the word length moment and
the nonquadratic remainder simultaneously for both comparison circles. -/
def required :=
  max (3*(8192*scale c)*225) (max (words v θ) (2*combined v θ))

theorem vertices_nonneg {m : ℕ} (hc : 0 < c) : 0 ≤ vertices m c θ := by
  have h := zero_lt_one.trans_le θ.pos
  unfold vertices
  positivity

theorem words_nonneg : 0 ≤ words v θ :=
  mul_nonneg (wordPrice_nonneg ..) (vertices_nonneg θ v.time)

theorem combined_nonneg : 0 ≤ combined v θ :=
  add_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (terminalPrice_nonneg ..))
    (vertices_nonneg θ v.time))
      (mul_nonneg (mul_nonneg (words_nonneg v θ) cutPrice_nonneg)
        (by unfold multiplier; positivity))

theorem maxwell_le : 3*(8192*scale c)*225 ≤ required v θ := le_max_left ..

theorem words_le : words v θ ≤ required v θ :=
  (le_max_left _ _).trans (le_max_right ..)

theorem combined_le : 2*combined v θ ≤ required v θ :=
  (le_max_right _ _).trans (le_max_right ..)
end ThermalCost

end KSVacuum.Haar.Forest.Rect.Slices

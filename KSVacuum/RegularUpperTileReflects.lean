import KSVacuum.RegularUpperTilePlan
import KSVacuum.RegularUpperTileAssembly

/-!
# Uniform-grid reflection for the sampled heat-kernel law with all three physical axes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MicroSlice.Tile.Local

namespace RunPlan
variable {c B β : ℝ}

theorem reflects (m : ℕ) (hc : 0 < c) (sf : scale c ≤ B)
    (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B) :
    Reflects m hc sf r₀ small := by
  intro N q l j _ a x q4 l4 z ρ pz hρ sm r _
  exact Layout.reflected a.m_pos (straight_steps hc sf r₀ small a x)
    (layout_at hc sf r₀ small a x q4 l4) (z := spacing m m z)
    pz hc hρ sm (a.spacings hc sf r₀ small z) r

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh

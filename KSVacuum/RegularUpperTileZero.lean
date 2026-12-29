import KSVacuum.RegularUpperTileRectangle
import KSVacuum.RegularUpperTileClose

/-!
# Starting the reflected-torus induction with the microscopic tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open RunPlan (spacing)
open MicroSlice MicroSlice.Tile MicroSlice.Tile.Local
namespace RectPlan
variable {m n i j : ℕ} {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

variable {τ D α A ρ H L b y z U E : ℝ} {R : ℕ} {hm : 0 < m}
  (d₀ : Region m n c z ρ (2*y) U E)
  (d : Budget (standardWindows m hm) R B β τ D α A ρ c H L b y)
  (seed : Seed B β τ D ρ c z H L y)
  (p : 0 < α) (gap : 200 ≤ R)

include hc sf r₀ small d₀ d seed p gap

theorem zero_bound {X Y T r s u : ℕ}
    [NeZero X] [NeZero Y] [NeZero T] [NeZero r] [NeZero s] [NeZero u]
    (ax : X = 2*(2*r)*8) (ay : Y = 2*(2*s)*8) (az : T = 2*(2*u)*8)
    (x : Band (2*y) U z z X) (y₁ : Band (2*y) U z z Y) (t : Band (2*y) U z z T)
    (e : z ≤ b) (cut : UnequalCut (manyRate (standardWindows m hm) R ρ c B)
      (U^3) (14*(U^3*c*E)) z) :
    (sampleLaw X Y T z c).real
      (fullEvent (A := 7) (B := 7) (C := 7) ax ay az (Program.identity 7 7 7) (threshold ρ z)) ≤
      Scales.tail (manyRate (standardWindows m hm) R ρ c B/2) z ^ tileCount r s u := by
  let f := zero X Y T hc sf r₀ small
  have w := zero_short X Y T hc sf r₀ small d p seed e d₀.rho_pos x y₁ t
    (m := m) (n := n)
  have v : (f.level 0).sites*z^3 ≤ U^3 := by
    rw [GridLevel.site_count]
    exact side_volume seed.pos x y₁ t
  have g : f.Spacings (spacing m n z) := fun i h => (Nat.not_lt_zero i h).elim
  exact d₀.close Shape.zero (zero_schedule hc sf r₀ small X Y T) Tiled.zero ax ay az ax ay az
    x y₁ t w g gap (manyRate_pos _ _ d₀.rho_pos hc r₀.positive) v cut
    (fun j h => (Nat.not_lt_zero j h).elim)

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh

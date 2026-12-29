import KSVacuum.RegularUpperTileZero
import KSVacuum.RegularUpperTileSuccessor

/-!
# Uniform probability bound for all admissible reflected rectangles at all depths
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

/-- At a given level the grid and the initial word can be chosen *after*
the earlier probability estimates are proved. This includes cuts at a
seam and shortened periods chosen from an exceptional block. -/
theorem reliable (cap : spacing m n z i ≤ b)
    (cut : UnequalCut (manyRate (standardWindows m hm) R ρ c B)
      (U^3) (14*(U^3*c*E)) (spacing m n z i)) :
    Reliable m n i c z ρ (manyRate (standardWindows m hm) R ρ c B) (2*y) U := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro a f t P shape
    cases shape with
    | zero =>
      intro X Y T r s u _ _ _ _ _ _ ax ay az x y₁ t₁
      exact zero_bound hc sf r₀ small d₀ d seed p gap ax ay az x y₁ t₁ cap cut
    | next _ _ x₀ y₀ e =>
      intro X Y T r s u _ _ _ _ _ _ ax ay az x y₁ t₁
      refine next_bound hc sf r₀ small d₀ d seed p gap x₀ y₀ e ax ay az x y₁ t₁ cap cut ?_
      intro i h
      have u₀ := d₀.spacing_pos i
      have g := spacing_gap d₀.large d₀.lower d₀.pos h
      have u₁ := (le_mul_of_one_le_left u₀.le (by norm_num : (1:ℝ) ≤ 65)).trans g
      intro _ _ _ _ shape' _ _ _ _ _ _ _ _ _ _ _ _ ax' ay' az' x' y' t'
      exact ih i h (u₁.trans cap) (cut.smaller (manyRate_pos _ _ d₀.rho_pos hc r₀.positive)
        (pow_nonneg d₀.cap _) u₀ u₁) shape' ax' ay' az' x' y' t'

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
